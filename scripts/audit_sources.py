#!/usr/bin/env python3
"""Reject proof placeholders/escape hatches outside Lean comments and strings.

This is a source hygiene check, not a substitute for reading theorem hypotheses.
The kernel dependency audit in Audit.lean is separate.
"""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]

def code_only(text):
    out = []
    i = 0
    depth = 0
    quoted = False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1
                i += 2
            elif text.startswith('-/', i):
                depth -= 1
                i += 2
            else:
                out.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif quoted:
            if text[i] == '\\':
                i += 2
            elif text[i] == '"':
                quoted = False
                i += 1
            else:
                out.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        elif text.startswith('/-', i):
            depth = 1
            i += 2
        elif text[i] == '"':
            quoted = True
            i += 1
        else:
            out.append(text[i])
            i += 1
    return ''.join(out)

bad = []
files = [p for p in ROOT.rglob('*.lean') if '.lake' not in p.parts]
pattern = re.compile(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b')
for path in sorted(files):
    code = code_only(path.read_text(encoding='utf-8'))
    for match in pattern.finditer(code):
        line = code[:match.start()].count('\n') + 1
        bad.append(f'{path.relative_to(ROOT)}:{line}: {match.group()}')
if bad:
    raise SystemExit('\n'.join(bad))
print(f'PASS: {len(files)} Lean source files; no placeholders, custom axioms, or listed escape hatches.')
print('Source hygiene is separate from the endpoint-type and kernel-dependency checks in Audit.lean.')
