# A006623 | Six rectangular Zarankiewicz thresholds

Carlo Corti

How many ones force two rows to share at least three ones? For an
`n` by `n-1` binary matrix the answer is the threshold `a(n)`.
Write `Z(m,N)` for the maximum avoiding weight on m rows and N columns.
Erasing ones preserves avoidance, so `a(n) = Z(n,n-1) + 1`.
Transposition changes the forbidden shape.

| n | Avoiding weight | a(n) | Construction |
|---|---:|---:|---|
| 12 | 58 | 59 | Cyclic biplane and arc |
| 13 | 64 | 65 | Deletion from the next witness |
| 14 | 72 | 73 | Explicit supports |
| 15 | 80 | 81 | Grid cut |
| 16 | 90 | 91 | Grid with one column removed |
| 17 | 100 | 101 | Grid with the full diagonal appended |

## Evidence

[The manuscript](paper/A006623.pdf) ([TeX source](paper/A006623.tex)) proves the upper bounds and explains
the constructions. At order 15 the key step is a classification of six
possible patterns on the heavy rows. At orders 12 and 17 the proof uses a
general bound for one more row than the number of points of a biplane.

[The indexed table](data/b006623.txt) contains consecutive decimal pairs
`n a(n)`. Indices 4 through 11 follow [OEIS revision 19](https://oeis.org/history/view?seq=A006623&v=19).
Andrew Kay already tabulates the maxima at 12 and 13.
Read [Definition 1.3 and Table A.2, p. 37](https://andrewkay.name/maths/Efficient_algorithms_for_the_Zarankiewicz_problem.pdf#page=37)
with row count across the top. The four external upper bounds used for
orders 13 through 16 are 64, 67, 71 and 75 at 13 rows and 12 through
15 columns respectively. Once the tools below are installed, the checks
need no network access.

[The witness file](data/a006623.txt) gives one matrix per new index.
Each header contains `n a(n) rows columns weight`, followed by one binary
string per row. Indices below start at zero.

- 12 uses translates of the residues 1,3,4,5,9 modulo 11 in shift order
  followed by the arc 0,1,3. Columns are in residue order.
- 14 reads the support display across each line, with columns
  `abcdefghijXYZ`. For 13 remove row 3 and column g.
- 15 to 17 use cells `4*x+y` of the 4 by 4 grid, in increasing order.
  Adjacent cells agree in exactly one coordinate. For 15 remove row 0
  and columns 1,2. For 16 remove column 0. For 17 append the indicator
  of 0,5,10,15.

## Reproduce the checks

From the repository root, use Python 3.10 or later (standard library,
tested with 3.12.3). Keep the tree clean. The checker verifies the exact
file list and [checksums](checks.sha256). The manifest covers every file
except itself, including `.gitignore`, which excludes local build products
from Git. Only the root `.git/` directory is ignored during verification.
The checker returns a nonzero exit status on failure.

```sh
python3 -B verify.py
```

Expected output is `PASS inventory, 14 thresholds (4..17), 6 witnesses (12..17)`.
This packaging verifier reconstructs the matrices from the paper’s
constructions, checks every weight and every pair of rows, and compares
both data files byte for byte. It uses the stated prefix and target
weights. The matrices prove attainability. The general upper bounds and
the light-row packing proof require the manuscript. The program does
not repeat the exploratory search or prove Kay's table.

To compare regenerated files without changing the originals, use
`python3 -B verify.py --emit a` or `python3 -B verify.py --emit b`.
These modes write only the requested table to standard output and skip
the distribution check.

For the additional formal checks, install [Elan](https://github.com/leanprover/elan)
and the toolchain `leanprover/lean4:v4.36.0`. Then run

```sh
python3 -B verify.py --lean
```

The driver runs `lean +v4.36.0 Tables.lean` inside `formal` and compares
all thirteen axiom reports with [the recorded run](formal/replay.txt).
Expect a second PASS line. [The Lean source](formal/Tables.lean) uses
Std and kernel reduction. It checks finite data, including the core
and trace tables. The paper describes the exact scope of each theorem.

## Rebuild the paper

Use pdfLaTeX with the packages listed in the preamble (TeX Live).
The bibliography is inline. From the repository root, build a separate
copy so the checksummed PDF stays intact. The binary output can vary
with the build environment and timestamps.

```sh
out=$(mktemp -d) || exit 1
for pass in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$out" paper/A006623.tex || exit 1
done
printf '%s\n' "$out/A006623.pdf"
```

## Citation and license

[GitHub repository](https://github.com/carcorti/A006623) ·
[Zenodo collection](https://doi.org/10.5281/zenodo.25320770)

This package is v1.0.1. The Zenodo DOI covers all releases.
For citation details see [CITATION.cff](CITATION.cff).
The [MIT license](LICENSE) applies.
