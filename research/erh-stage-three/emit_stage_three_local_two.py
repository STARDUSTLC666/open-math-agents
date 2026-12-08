"""Emit the first exact local ideal-count block; integer arithmetic only."""
import argparse
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def generate():
    fields = json.loads((HERE / "stage-three-fields.json").read_text())["fields"][12:]
    keys = []
    for field in fields:
        c, b, a, lead = field["rep"]
        assert lead == 1
        keys.append(4 * (a % 2) + 2 * (b % 2) + c % 2)
    degrees = [[1], [1, 2], [1, 1], [3], [1, 1], [3], [1, 2], [1]]
    tables = []
    for ds in degrees:
        v = [1] + [0] * 13
        for d in ds:
            for e in range(d, 14):
                v[e] += v[e-d]
        tables.append(v)
    return keys, tables


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    keys, tables = generate()
    target = HERE / "StageThreeCubicLocalTwoData.lean"
    text = """import StageThreeCubicFactorCertificate

/-! Generated integer data for the prime-two local ideal-count block. -/
namespace OMA.StageThreeCubicLocalTwoData

def rowKeys : Array (Fin 8) := #[KEYS]

def values : Array (Array ℕ) := #[
ROWS
]

end OMA.StageThreeCubicLocalTwoData

#print axioms OMA.StageThreeCubicLocalTwoData.values
""".replace("KEYS", ", ".join(map(str, keys))).replace(
        "ROWS", ",\n".join("  #[" + ", ".join(map(str, v)) + "]" for v in tables))
    if args.check:
        assert target.read_text(encoding="utf-8") == text, "Generated local-two data differs"
        print("PASS: 56 row labels and 8 x 14 local coefficient values reproduced.")
    else:
        target.write_text(text, encoding="utf-8", newline="\n")
        print("Wrote", target.name)


if __name__ == "__main__":
    main()
