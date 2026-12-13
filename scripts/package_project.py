#!/usr/bin/env python3
"""Package source, documentation and recorded checks; exclude compiled caches."""
from pathlib import Path
import hashlib
import zipfile

root = Path(__file__).resolve().parents[1]
dest = root.parent / 'Operational_L_HOD_Lean_Checked.zip'
suffixes = {'.lean', '.md', '.toml', '.json', '.py', '.sh', '.txt', '.log'}
files = sorted(
    p for p in root.rglob('*')
    if p.is_file() and '.lake' not in p.parts
    and p.name != 'SHA256SUMS.txt'
    and (p.suffix in suffixes or p.name == 'lean-toolchain')
)
manifest = root / 'SHA256SUMS.txt'
manifest.write_text(''.join(
    f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(root).as_posix()}\n'
    for p in files
), encoding='utf-8')
files.append(manifest)
with zipfile.ZipFile(dest, 'w', compression=zipfile.ZIP_DEFLATED) as archive:
    for p in files:
        archive.write(p, (Path(root.name) / p.relative_to(root)).as_posix())
print(f'Created {dest.name}: {len(files)} files, {dest.stat().st_size} bytes')
print(f'SHA-256: {hashlib.sha256(dest.read_bytes()).hexdigest()}')
