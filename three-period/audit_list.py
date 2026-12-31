"""Regenerate a Lean axiom inspection for every named theorem in this project."""
from pathlib import Path
import re

def generate():
    lines = ["import Econometrics"]
    seen = set()
    for path in sorted(Path('Econometrics').glob('*.lean')):
        scope = []
        lines.extend(['', '-- ' + path.stem])
        for line in path.read_text().splitlines():
            if line.startswith("namespace "):
                scope.append(line.split()[1])
            if line.startswith("end "):
                assert line.split()[1] == scope.pop(), (path, line)
            result = re.match(r'^(?:@\[.*\] )?(?:theorem|lemma) (\S+)', line)
            if result:
                name = ".".join(scope + [result[1]])
                assert name not in seen
                seen.add(name)
                lines.append("#print axioms " + name)
        assert not scope, path
    return "\n".join(lines) + "\n"

if __name__ == '__main__':
    Path("Audit.lean").write_text(generate())
