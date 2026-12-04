"""Enumerate the B=3 presentations and replay field isomorphisms using only integers."""
import argparse
import json
from fractions import Fraction
from itertools import product
from math import gcd, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
PATH = HERE / 'stage-three-fields.json'
R = range(-3, 4)
# None of these primes divides any of the 226 cubic polynomial discriminants.
PRIMES = (47, 53, 71, 73, 89, 97, 101, 103, 127, 131, 137, 149, 151, 157, 163)


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def at(p, x):
    v = 0
    for a in reversed(p):
        v = v*x + a
    return v


def disc(p):
    if len(p) == 2:
        return 1
    if len(p) == 3:
        c, b, _ = p
        return b*b - 4*c
    c, b, a, _ = p
    return a*a*b*b - 4*b**3 - 4*a**3*c - 27*c*c + 18*a*b*c


def squarefree(d):
    require(d != 0, 'zero discriminant')
    for k in range(2, isqrt(abs(d))+1):
        while d % (k*k) == 0:
            d //= k*k
    return d


def eligible():
    # The sole monic constant is a unit. For degrees 2 and 3 a rational
    # factor is equivalent to a rational root, integral by monicity.
    for degree in (1, 2, 3):
        for low in product(R, repeat=degree):
            p = (*low, 1)
            if degree == 2:
                d = disc(p)
                if d >= 0 and isqrt(d)**2 == d:
                    continue
            if degree == 3:
                c = p[0]
                if not c or any(at(p, x) == 0 for x in R if x and c % x == 0):
                    continue
            yield p


def signature(p):
    d = disc(p)
    if len(p) < 4:
        return len(p)-1, squarefree(d), ()
    # At primes prime to the polynomial discriminant the number of linear
    # factors is the number of residue-degree-one primes of the field.
    require(all(d % l for l in PRIMES), 'bad comparison prime')
    return 3, squarefree(d), tuple(sum(at(p, x) % l == 0 for x in range(l)) for l in PRIMES)


def mul_mod(x, y, f):
    m = len(f)-1
    v = [0] * (2*m-1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            v[i+j] += a*b
    for i in range(2*m-2, m-1, -1):
        for j in range(m):
            v[i-m+j] -= v[i]*f[j]
    return v[:m]


def root_check(p, f, num, den):
    m = len(f)-1
    if not (m == len(p)-1 == len(num) and den > 0):
        return False
    v, d = [1] + [0]*(m-1), 1
    for a in reversed(p[:-1]):
        v = mul_mod(v, num, f)
        d *= den
        v[0] += a*d
    return not any(v)


def witness(p, f):
    if len(f) == 2:
        return [-p[0]], 1
    if p == f:
        return [0, 1] + [0]*(len(f)-3), 1
    if len(f) == 3:
        ratio = Fraction(disc(p), disc(f))
        k = Fraction(isqrt(ratio.numerator), isqrt(ratio.denominator))
        require(k*k == ratio, 'quadratic squareclass mismatch')
        v = (k*f[1]-p[1])/2
        den = k.denominator*v.denominator//gcd(k.denominator, v.denominator)
        return [int(v*den), int(k*den)], den
    # Trace fixes the constant coefficient of the image. Equality of prime
    # signatures only proposes a group; a verified root is mandatory.
    c, b, a, _ = f
    for bound in (1, 2, 4, 8, 16, 32):
        for den in (1, 2, 3, 4, 6, 9):
            for v, w in product(range(-bound, bound+1), repeat=2):
                u3 = -p[2]*den + a*v - (a*a-2*b)*w
                if u3 % 3 or (v == 0 and w == 0):
                    continue
                num = [u3//3, v, w]
                if gcd(den, *num) == 1 and root_check(p, f, num, den):
                    return num, den
    raise ValueError(f'No proved map: {p} -> {f}')


def generate():
    groups = {}
    for p in eligible():
        groups.setdefault(signature(p), []).append(p)
    rows = []
    for (degree, sq, sig), ps in sorted(groups.items()):
        rep = min(ps, key=lambda f: (abs(disc(f)), sum(map(abs, f)), f))
        maps = []
        for p in ps:
            num, den = witness(p, rep)
            maps.append(dict(p=list(p), num=num, den=den))
        rows.append(dict(degree=degree, disc_squareclass=sq, good_prime_root_counts=list(sig),
                         rep=list(rep), maps=maps))
    return dict(B=3, coefficient_order='constant first, leading one included', primes=list(PRIMES), fields=rows)


def verify(data):
    require(data['B'] == 3 and data['primes'] == list(PRIMES), 'unexpected metadata')
    require(all(l > 1 and all(l%j for j in range(2, isqrt(l)+1)) for l in PRIMES), 'nonprime')
    all_eq = set(eligible())
    seen, sigs = set(), set()
    for row in data['fields']:
        f = tuple(row['rep']); sig = signature(f)
        require(f in all_eq and sig == (row['degree'], row['disc_squareclass'], tuple(row['good_prime_root_counts'])), 'bad representative')
        require(sig not in sigs, 'no separation witness'); sigs.add(sig)
        for r in row['maps']:
            p = tuple(r['p'])
            require(p in all_eq and p not in seen and signature(p) == sig, 'bad partition')
            require(all(type(x) is int for x in [*r['num'], r['den']]) and root_check(p, f, r['num'], r['den']), 'invalid field map')
            seen.add(p)
    require(seen == all_eq, 'incomplete coverage')
    return ([sum(len(p) == d+1 for p in all_eq) for d in (1, 2, 3)],
            [sum(s[0] == d for s in sigs) for d in (1, 2, 3)])


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__); ap.add_argument('--rebuild', action='store_true')
    rebuild = ap.parse_args().rebuild
    data = generate() if rebuild else json.loads(PATH.read_text(encoding='utf-8'))
    eqs, fields = verify(data)
    if rebuild:
        PATH.write_text(json.dumps(data, separators=(',', ':'))+'\n', encoding='utf-8')
    print(f'PASS: {eqs} equations, {fields} field classes; {sum(eqs)} explicit maps checked.')
