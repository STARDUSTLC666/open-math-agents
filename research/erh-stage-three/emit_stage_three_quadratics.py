"""Generate dyadic checkpoints for the stage-three periodic Dirichlet factors."""
from argparse import ArgumentParser
from functools import cache
from math import factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from emit_stage_three_rational import SCALE, ZERO, add, integer, log_nat, mul, neg, ratio, rise, times, total


N = 512
ORDERS = 27
BLOCK = 32
GROUP = 16
ROWS = {
    "Neg3": (3, (0, 1, -1)),
    "Neg4": (4, (0, 1, 0, -1)),
    "Pos5": (5, (0, 1, -1, -1, 1)),
    "Neg7": (7, (0, 1, 1, -1, 1, -1, -1)),
    "Neg8": (8, (0, 1, 0, 1, 0, -1, 0, -1)),
    "Pos8": (8, (0, 1, 0, -1, 0, -1, 0, 1)),
    "Pos12": (12, (0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1)),
}


def lean_box(box):
    return f"⟨{box[0]}, {box[1]}⟩"


@cache
def power_box(a, b, k, j):
    logarithm = add(log_nat(a), neg(log_nat(b)))
    if a < b:
        logarithm = neg(logarithm)
    lo, hi = logarithm
    denominator = SCALE**j * factorial(j) * a**k
    weight = SCALE * b**k
    value = weight * max(0, lo)**j // denominator, weight * max(0, hi)**j // denominator + 1
    return neg(value) if a >= b and j % 2 else value


def endpoint(a, b, j):
    def p(k):
        return lambda i: power_box(a, b, k, i)

    value = add(times(p(1), lambda i: integer((-1)**i), j), mul(ratio(1, 2), p(2)(j)))
    for degree, exponent, denominator, sign in ((1, 3, 12, -1), (3, 5, 720, 1), (5, 7, 30240, -1)):
        term = mul(ratio(1, denominator), times(lambda i: rise(degree, i), p(exponent), j))
        value = add(value, term if sign > 0 else neg(term))
    return value


def periodic_sum(q, character, j):
    terms = []
    for r, value in enumerate(character):
        if value == 0:
            continue
        a = r or q
        finite = total(power_box(a + q * i, q, 2, j) for i in range(N))
        terms.append(mul(integer(value), add(finite, endpoint(a + q * N, q, j))))
    return total(terms or [ZERO])


def log_data(count):
    lines = [
        "import StageThreeLogs", "",
        "/-! Dyadic logarithm checkpoints emitted by emit_stage_three_quadratics.py. -/",
        "namespace OMA.StageThreeQuadraticLogData", "open StageThreeFixed", "",
    ]
    for i in range(count):
        entries = ",\n  ".join(lean_box(log_nat(m)) for m in range(i * BLOCK + 1, (i + 1) * BLOCK + 1))
        lines += [f"private def b{i} : Array Box := #[\n  {entries}\n]", ""]
    chunks = [", ".join(f"b{i}" for i in range(j, min(j + GROUP, count))) for j in range(0, count, GROUP)]
    for i, chunk in enumerate(chunks):
        lines += [f"private def group{i} : Array (Array Box) := #[{chunk}]", ""]
    lines += [
        "private def groups : Array (Array (Array Box)) := #[" + ", ".join(f"group{i}" for i in range(len(chunks))) + "]",
        "", "def logBox (m : ℕ) : Box :=",
        "  let i := m - 1",
        f"  let group := groups[i / {BLOCK * GROUP}]?.getD #[]",
        f"  let block := group[(i / {BLOCK}) % {GROUP}]?.getD #[]",
        f"  block[i % {BLOCK}]?.getD (StageThreeLogs.logNat m)", "",
        "end OMA.StageThreeQuadraticLogData", "",
        "#print axioms OMA.StageThreeQuadraticLogData.logBox", "",
    ]
    return "\n".join(lines)


def log_check(group):
    label = f"StageThreeQuadraticLog{group}"
    first = group * GROUP
    lines = [
        "import StageThreeQuadraticLogData", "",
        f"namespace OMA.{label}", "open StageThreeQuadraticLogData", "",
        "set_option maxRecDepth 16000", "set_option maxHeartbeats 3000000", "",
    ]
    for slot in range(GROUP):
        n = BLOCK * (first + slot) + 1
        lines += [
            f"private theorem check{slot} : ∀ i : Fin {BLOCK},",
            f"    logBox ({n}+i.val) = StageThreeLogs.logNat ({n}+i.val) := by decide +kernel", "",
        ]
    lines += [
        f"theorem sound (m : ℕ) (lo : {1+first*BLOCK} ≤ m) (hi : m < {1+(first+GROUP)*BLOCK}) :",
        "    StageThreeFixed.Contains (logBox m) (Real.log m) := by",
        f"  let i : Fin {BLOCK} := ⟨(m-{1+first*BLOCK})%{BLOCK}, by omega⟩",
        f"  let g := (m-{1+first*BLOCK})/{BLOCK}",
        f"  have hg : g < {GROUP} := by dsimp [g]; omega",
        f"  have he : m = {1+first*BLOCK}+g*{BLOCK}+i.val := by dsimp [g, i]; omega",
        "  have hc : logBox m = StageThreeLogs.logNat m := by",
        "    rw [he]",
        "    interval_cases g",
    ]
    lines.extend(f"    · exact check{slot} i" for slot in range(GROUP))
    lines += [
        "  rw [hc]", "  exact StageThreeLogs.logNat_sound (by omega)", "",
        f"end OMA.{label}", "", f"#print axioms OMA.{label}.sound", "",
    ]
    return "\n".join(lines)


def row_data(name, q, character):
    label = f"StageThreeQuadratic{name}"
    model = f".{name[0].lower() + name[1:]}"
    lines = [
        "import StageThreeQuadraticReplay", "",
        f"namespace OMA.{label}", "open StageThreeQuadraticReplay StageThreeQuadraticBoxes",
        "open StageThreeQuadraticLogData StageThreeSeriesBoxes StageThreeRationalBoxes",
        "open StageThreeFixed (Box)", "",
        "set_option maxRecDepth 24000", "set_option maxHeartbeats 12000000", "",
        f"private abbrev d : StageTwoRows.Model := {model}",
        "private def table : Array Box := #[",
    ]
    lines.extend(f"  {lean_box(periodic_sum(q, character, j))}," for j in range(ORDERS))
    lines += ["]", "", "private def exactSum := rowSum d", ""]
    for j in range(ORDERS):
        lines += [
            f"private theorem sum{j} : table[{j}]? = some (exactSum {j}) := by decide +kernel",
        ]
    lines += [
        "",
        "private theorem checked_sum (j : Fin 27) : table[j.val]? = some (rowSum d j) := by",
        "  fin_cases j",
    ]
    lines.extend(f"  · exact sum{j}" for j in range(ORDERS))
    lines += [
        "", "private def approximant := rowApprox d table", "",
        "private theorem checked_near (j : ℕ) (hj : j < 27) :",
        "    Near (scaledBox approximant j) (rowCenter d j) := by", "  interval_cases j",
    ]
    lines += [
        "  all_goals decide +kernel", "",
        "theorem pass (hrat : Sound StageThreeRationalReplay.checkedInputs",
        "      (StageThreeTaylor.jet 2 (StageThreeRationalAnalytic.approximation 1 512)))",
        f"    (hl : ∀ m, 0 < m → m ≤ {q * (N + 1)} →",
        "      StageThreeFixed.Contains (logBox m) (Real.log m)) :",
        "    RowPass d :=",
        "  pass_of_replay d (by decide) table hrat hl rfl checked_sum checked_near", "",
        f"end OMA.{label}", "", f"#print axioms OMA.{label}.pass", "",
    ]
    return "\n".join(lines)


def main():
    parser = ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    count = (max(q for q, _ in ROWS.values()) * (N + 1) + BLOCK * GROUP - 1) // (BLOCK * GROUP)
    files = {"StageThreeQuadraticLogData.lean": log_data(count * GROUP)}
    for i in range(count):
        files[f"StageThreeQuadraticLog{i}.lean"] = log_check(i)
    for name, (q, character) in ROWS.items():
        files[f"StageThreeQuadratic{name}.lean"] = row_data(name, q, character)
    for filename, generated in files.items():
        path = root / filename
        if args.check:
            if path.read_text(encoding="utf-8") != generated:
                raise SystemExit(f"{filename} differs from the reproducible checkpoint table.")
        elif not path.exists() or path.read_text(encoding="utf-8") != generated:
            path.write_text(generated, encoding="utf-8", newline="\n")
    print(f"{len(files)} quadratic checkpoint sources {'match' if args.check else 'written'}.")


if __name__ == "__main__":
    main()
