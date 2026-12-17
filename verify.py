"""Reconstruct the six witnesses and verify the local A006623 distribution."""
import argparse
import hashlib
from itertools import combinations
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PAPER = "paper/A006623.tex"
A, B = "data/a006623.txt", "data/b006623.txt"
FILES = {PAPER, "paper/A006623.pdf", A, B, "verify.py", "README.md", "CITATION.cff", "LICENSE",
         ".gitignore", "formal/Tables.lean", "formal/replay.txt"}
PREFIX = (10, 15, 20, 25, 32, 37, 43, 51)
WEIGHTS = (58, 64, 72, 80, 90, 100)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def inventory():
    manifest = "checks.sha256"
    paths = set()
    for path in ROOT.rglob("*"):
        rel = path.relative_to(ROOT)
        if rel.parts[0] == ".git" and (ROOT / ".git").is_dir():
            continue
        require(not path.is_symlink(), f"unexpected link {rel}")
        if path.is_dir():
            require(str(rel) in {"formal", "paper", "data"}, f"extra folder {rel}")
        else:
            require(path.is_file(), f"unexpected entry {rel}")
            paths.add(str(rel))
    require(paths == FILES | {manifest}, f"inventory mismatch {paths ^ (FILES | {manifest})}")
    expected = "".join(f"{hashlib.sha256((ROOT / f).read_bytes()).hexdigest()}  {f}\n"
                       for f in sorted(FILES))
    require((ROOT / manifest).read_bytes() == expected.encode(), "checksum mismatch")


def witnesses():
    def matrix(rows, labels):
        return ["".join("1" if j in row else "0" for j in labels) for row in rows]

    cyclic = [{(a + i) % 11 for a in (1, 3, 4, 5, 9)} for i in range(11)]
    yield matrix(cyclic + [{0, 1, 3}], range(11))

    labels = "abcdefghijXYZ"
    text = (ROOT / PAPER).read_text(encoding="utf-8")
    rows = re.findall(r"\\mathtt\{([a-jXYZ]{5,6})\}", text.split("The two initial rows")[0])
    require(len(rows) == 14 and rows[3] == "acghX", "check order-14 display")
    yield matrix(rows[:3] + rows[4:], labels.replace("g", ""))
    yield matrix(rows, labels)

    grid = [{j for j in range(16) if i != j and (i//4 == j//4 or i%4 == j%4)}
            for i in range(16)]
    yield matrix(grid[1:], [0] + list(range(3, 16)))
    yield matrix(grid, range(1, 16))
    yield matrix(grid + [{0, 5, 10, 15}], range(16))


def tables():
    lines = ["# A006623. Avoiding witnesses for n = 12..17.",
             "# Header per block: n a(n) rows columns weight. Binary rows follow.",
             "# For column labels and constructions see README.md."]
    for n, (rows, w) in enumerate(zip(witnesses(), WEIGHTS, strict=True), 12):
        require(len(rows) == n and all(len(r) == n-1 for r in rows), f"shape {n}")
        require(sum(r.count("1") for r in rows) == w, f"weight {n}")
        for x, y in combinations(rows, 2):
            require(sum(a == b == "1" for a, b in zip(x, y)) <= 2, f"overlap {n}")
        lines.extend(["", f"{n} {w+1} {n} {n-1} {w}", *rows])
    values = PREFIX + tuple(w+1 for w in WEIGHTS)
    return {A: "\n".join(lines)+"\n\n",
            B: "".join(f"{i} {v}\n" for i, v in enumerate(values, 4))+"\n"}


def replay():
    folder = ROOT / "formal"
    result = subprocess.run(["lean", "+v4.36.0", "Tables.lean"], cwd=folder,
                            check=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    expected = (folder / "replay.txt").read_bytes().splitlines()[3:-1]
    require(len(expected) == 13 and result.stdout.splitlines() == expected,
            "Lean output differs from the 13 recorded axiom reports")
    print("PASS Lean 4.36.0: 13 axiom reports match")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--lean", action="store_true", help="also replay the Lean checks")
    mode.add_argument("--emit", choices=["a", "b"], help="write a reconstructed table to stdout")
    args = parser.parse_args()
    data = tables()
    if args.emit:
        sys.stdout.buffer.write(data[A if args.emit == "a" else B].encode("ascii"))
        return
    inventory()
    for f, content in data.items():
        require((ROOT / f).read_bytes() == content.encode("ascii"), f"data mismatch {f}")
    print("PASS inventory, 14 thresholds (4..17), 6 witnesses (12..17)")
    if args.lean:
        replay()


if __name__ == "__main__":
    main()
