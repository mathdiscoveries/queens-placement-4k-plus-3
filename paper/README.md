# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact verification, structural enumeration, and receipt auditing for Gardner's minimum no-3-in-a-line problem on (4k + 3) x (4k + 3) boards. | Section 5 | 1 s |
| `paper/figures/make_box_and_covers.py` | Generate Figure 2: Square bounding-box obstruction and all diagonal covers of 4x4 grids in B_7 (k=1). | not named in the text | 2 s |
| `paper/figures/make_coeff_and_puncture.py` | Generate Figure 1: Alon closed-form orbits vs balanced zero & punctured-grid Lagrange mechanism. | not named in the text | 1 s |
| `paper/figures/make_hero_queens_4k3.py` | Generate the 3-panel hero banner for queens-placement-4k-plus-3 (300 DPI). | not named in the text | 2 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The Python import scan found matplotlib, numpy.

These files belong to the edition 2026-12-28-v7 of the paper.

## Checksums

`SHA256SUMS` covers the files that were laid into this folder and its subfolders for the paper, except this `README.md` and `SHA256SUMS` itself. A file here that it does not list comes with the Lean package. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `lean-inputs/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `7acfc2dd8050930bdd5a574712f9833650e0127a0e5d0b68d0a20e29cdea0163`; of this copy: `6f6c06f476f727d9cbd89e58cdd97bb07737c51a2986bc79aaa8ee5ba43c7f68`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `3d8a81982b4f829d70cfe308da94a0ea170596404cff190126f748872767cb23`; of this copy: `61d7fc3ba7c56b319e74ea9ee40ff19abae77e5facbff1e119e130f55191b876`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and where no path is given the output goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `34363dce196800475a0c5852349fe6f3247205edb35065cd07e929a435ad35d4`; of this copy: `6f6c06f476f727d9cbd89e58cdd97bb07737c51a2986bc79aaa8ee5ba43c7f68`.
- `compute.py`: the descriptions are those of the corrected paper; the code is the same. SHA-256 of the original: `b391a4c678c3b79743bb5793acccdf363636ec4efcc8a7bd2d448cec3f560966`; of this copy: `12db417d3b4f77bc8b01a2621525d012ba6eb280568cb681a2340a71fe7de1c8`.
