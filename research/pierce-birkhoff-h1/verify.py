import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
FC_COMMIT = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MATHLIB_COMMIT = '0df444a360eaa60ab8c11dca51a86af692955474'
PARENT_BLOB = '58a496c3d3b934c89da01fa9616eebbc7c56e641'
PARENT = 'OMAReductions/R_PierceBirkhoff_pierce_birkhoff_conjecture_dim_two_R1.lean'
DECLARATIONS = ['OMA.disproof', 'PierceCounterexample.parabola_difference', 'PierceCounterexample.no_separator']
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

def run(command, cwd, env=None):
    result = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding='utf-8')
    if result.returncode:
        print(result.stdout, end='')
        raise RuntimeError('Command failed: ' + str(command[0]))
    return result.stdout

parser = argparse.ArgumentParser(description='Recompile the exact H1 disproof and audit its axioms.')
parser.add_argument('--formal-conjectures', type=Path, required=True)
parser.add_argument('--lake', default='lake')
parser.add_argument('--inside-lake', action='store_true', help=argparse.SUPPRESS)
args = parser.parse_args()
fc = args.formal_conjectures.resolve()
if not args.inside_lake:
    result = subprocess.run([args.lake, 'env', sys.executable, str(Path(__file__).resolve()),
                             '--formal-conjectures', str(fc), '--inside-lake'], cwd=fc)
    sys.exit(result.returncode)

if run(['git', 'rev-parse', 'HEAD'], fc).strip() != FC_COMMIT:
    raise RuntimeError('Use the pinned formal-conjectures revision documented in README.md.')
if run(['git', 'rev-parse', 'HEAD'], fc / '.lake/packages/mathlib').strip() != MATHLIB_COMMIT:
    raise RuntimeError('Mathlib revision does not match the recorded environment.')
for rel, expected in json.loads((ROOT / 'sources.json').read_text(encoding='utf-8')).items():
    if hashlib.sha256((ROOT / rel).read_bytes()).hexdigest() != expected:
        raise RuntimeError('Source hash mismatch: ' + rel)
raw = (ROOT / PARENT).read_bytes()
if hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest() != PARENT_BLOB:
    raise RuntimeError('Parent is not the exact recorded upstream Git blob.')
lean = shutil.which('lean')
if not lean:
    raise RuntimeError('Lean executable not found in the Lake environment.')
version = run([lean, '--version'], fc).strip()
if not re.search(r'\b4\.33\.1\b', version):
    raise RuntimeError('Expected Lean 4.33.1: ' + version)
env = os.environ.copy()
env['LEAN_PATH'] = str(ROOT) + os.pathsep + env.get('LEAN_PATH', '')
logs = []
for rel in [PARENT, 'PierceFalseStep.lean']:
    print("Compiling " + rel, flush=True)
    source = ROOT / rel
    logs.append(run([lean, '--root=' + str(ROOT), '-o', str(source.with_suffix('.olean')), str(source)], fc, env))
print('Auditing exact target and axioms', flush=True)
audit = run([lean, '--root=' + str(ROOT), str(ROOT / 'Audit.lean')], fc, env)
logs.append(audit)
log = ''.join(logs)
if 'warning:' in log or 'error:' in log:
    raise RuntimeError('Unexpected Lean diagnostic:\n' + log)
axioms = {}
for declaration in DECLARATIONS:
    m = re.search(re.escape("'" + declaration + "'") + r' depends on axioms: \[([^\]]*)\]', audit)
    if m:
        used = {a.strip() for a in m[1].split(',') if a.strip()}
    elif "'" + declaration + "' does not depend on any axioms" in audit:
        used = set()
    else:
        raise RuntimeError('Missing axiom report: ' + declaration)
    if not used <= ALLOWED_AXIOMS:
        raise RuntimeError('Unexpected axioms: ' + repr(used - ALLOWED_AXIOMS))
    axioms[declaration] = sorted(used)
receipt = {
    'target': 'OMA.R_PierceBirkhoff_pierce_birkhoff_conjecture_dim_two_R1.H1',
    'theorem': 'OMA.disproof', 'polarity': 'disproof', 'exit_code': 0,
    'lean_version': version, 'formal_conjectures_commit': FC_COMMIT,
    'mathlib_commit': MATHLIB_COMMIT, 'parent_git_blob': PARENT_BLOB,
    'axioms': axioms, 'source_sha256': json.loads((ROOT / 'sources.json').read_text(encoding='utf-8')),
    'warnings': 0, 'rechecked_at_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'scope': 'Local kernel verification of a false reduction hypothesis; not platform acceptance or a refutation of the original Pierce-Birkhoff theorem.'
}
(ROOT / 'verification.json').write_text(json.dumps(receipt, indent=2) + '\n', encoding='utf-8')
(ROOT / 'lean-audit.log').write_text(log, encoding='utf-8')
print(log, end='')
print(json.dumps(receipt, indent=2))
