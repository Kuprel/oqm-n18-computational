"""Static check of the 0.5035 <= p <= 1 proof. Standard library only; Lean is not needed.

  python3 -B check_5035.py            files in this repository
  python3 -B check_5035.py --data DIR also the generated files unpacked in DIR

It checks that every file matches its SHA-256 in modules.txt or inputs.txt, that no source uses
sorry, a new axiom or a compiler override, that every import and every text file read by a source
is listed, and that the proved boxes cover tilts [0,1] and c = 2p-1 in [0.007, 0.06]. It does not
run Lean.
"""
import argparse
import hashlib
from pathlib import Path
import posixpath
import re
import sys

BAD = re.compile(r"\b(sorry|admit|unsafe|implemented_by|extern|csimp|skipKernelTC|debug\.\w+)\b|^\s*axiom\b", re.M)
READS = re.compile(r'\binclude_(?:str|bytes)\s+"([^"]+)"')
STATED = re.compile(r"theorem done\b[^\n]*?:\s*[\w.]*Done\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)")
COVERS = ("N18.Radial.ChartLatitudeDescentG", "N18.Radial.ChartLatitudeDescentF", "N18.Radial.ChartLatitudeDescentE", "N18.Radial.ChartLatitudeDescentC")
GOAL = (0, 1000000, 7000, 60000)


def strip(text):
    """Drop comments and string literals, which hold prose and packed tables."""
    out, i, depth = [], 0, 0
    pattern = re.compile(r'/-|-/|--[^\n]*|r#".*?"#|"(?:\\.|[^"\\])*"', re.S)
    for m in pattern.finditer(text):
        if not depth:
            out.append(text[i:m.start()])
        t = m[0]
        if t == "/-":
            depth += 1
        elif t == "-/":
            depth = max(0, depth - 1)
        elif not depth and not t.startswith("--"):
            out.append('""')
        i = m.end()
    if not depth:
        out.append(text[i:])
    return "".join(out)


def gaps(boxes, goal):
    """Parts of the goal rectangle that no box covers, on the grid of all box edges."""
    x0, x1, y0, y1 = goal
    ys = sorted({y0, y1} | {y for b in boxes for y in b[2:] if y0 < y < y1})
    missing = []
    for lo, hi in zip(ys, ys[1:]):
        at = x0
        for a, b in sorted((b[0], b[1]) for b in boxes if b[2] <= lo and hi <= b[3]):
            if a > at:
                missing.append((at, a, lo, hi))
            at = max(at, b)
        if at < x1:
            missing.append((at, x1, lo, hi))
    return missing


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--data", type=Path, help="folder with the unpacked generated files")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    errors, listed, inputs, wanted, read, absent, imports = [], {}, {}, set(), 0, 0, {}
    for line in (here / "modules.txt").read_text().splitlines():
        digest, size, module = line.split()
        listed[module] = digest
    for line in (here / "inputs.txt").read_text().splitlines():
        digest, size, name = line.split()
        inputs[name] = digest
    boxes = {}
    for line in (here / "boxes.txt").read_text().splitlines():
        module, *rect = line.split()
        boxes[module] = tuple(map(int, rect))

    def find(name):
        places = [here / name] + ([args.data / name] if args.data else [])
        return next((p for p in places if p.is_file()), None)

    for module, digest in listed.items():
        name = module.replace(".", "/") + ".lean"
        path = find(name)
        if path is None:
            absent += 1
            continue
        raw = path.read_bytes()
        read += 1
        if hashlib.sha256(raw).hexdigest() != digest:
            errors.append(f"{module}: SHA-256 differs from modules.txt")
        text = strip(raw.decode())
        for other in READS.findall(raw.decode()):
            other = posixpath.normpath(posixpath.join(posixpath.dirname(name), other))
            wanted.add(other)
            if other not in inputs:
                errors.append(f"{module}: reads {other}, which is not listed")
        for m in BAD.finditer(text):
            errors.append(f"{module}: contains {m[0].strip()}")
        imports[module] = re.findall(r"^import (\S+)", text, re.M)
        for other in imports[module]:
            if other.startswith("N18") and other not in listed:
                errors.append(f"{module}: import {other} is not listed")
        if module in boxes:
            stated = STATED.search(text)
            if not stated or boxes[module] != tuple(map(int, stated.groups())):
                errors.append(f"{module}: its theorem states a different box")
    given = 0
    for name, digest in inputs.items():
        path = find(name)
        if path is None:
            continue
        given += 1
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            errors.append(f"{name}: SHA-256 differs from inputs.txt")
    if args.data and absent:
        errors.append(f"{absent} listed files are missing")
    if args.data and given < len(inputs):
        errors.append(f"{len(inputs) - given} listed input files are missing")
    if not absent and wanted != set(inputs):
        errors.append("inputs.txt does not list exactly the files that the sources read")
    used = {m for cover in COVERS for m in imports.get(cover, []) if m in boxes}
    if used != set(boxes):
        errors.append("the four cover modules do not import exactly the listed boxes")
    missing = gaps(list(boxes.values()), GOAL)
    if missing:
        errors.append(f"boxes leave {len(missing)} gaps, first {missing[0]}")
    for e in errors[:20]:
        print("ERROR", e)
    print(f"{read} of {len(listed)} files read and matched" if not errors else f"{read} of {len(listed)} files read")
    if given:
        print(f"{given} of {len(inputs)} input files read" + ("" if errors else " and matched"))
    if (absent or given < len(inputs)) and not args.data:
        print(f"{absent} generated files and {len(inputs) - given} input files are not in this repository (see README)")
    print(f"{len(boxes)} boxes", "cover tilts [0, 1] and c in [0.007, 0.06]" if not missing else "do NOT cover the rectangle")
    print("FAILED" if errors else "PASSED")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
