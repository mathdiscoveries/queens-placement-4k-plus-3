# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact verification, structural enumeration, and receipt auditing for Gardner's minimum no-3-in-a-line problem on (4k + 3) x (4k + 3) boards. | Section 5 | 1 s |
| `paper/figures/make_box_and_covers.py` | Generate Figure 2: Square bounding-box obstruction and all diagonal covers of 4x4 grids in B_7 (k=1). | not named in the text | 2 s |
| `paper/figures/make_coeff_and_puncture.py` | Generate Figure 1: Alon closed-form orbits vs balanced zero & punctured-grid Lagrange mechanism. | not named in the text | 2 s |
| `paper/figures/make_hero_queens_4k3.py` | Generate the 3-panel hero banner for queens-placement-4k-plus-3 (300 DPI). | not named in the text | 2 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. The `numbers.json` that they gave is the copy here, not the original that Checksums names beside it. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib, numpy.

These files belong to the edition 2027-01-02-v6 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2027-01-02-v8 -->

## Checksums

`SHA256SUMS` covers the files that were laid into this folder and its subfolders for the paper, except this `README.md` and `SHA256SUMS` itself. A file here that it does not list comes with the Lean package. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `lean-inputs/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `7acfc2dd8050930bdd5a574712f9833650e0127a0e5d0b68d0a20e29cdea0163`; of this copy: `6f6c06f476f727d9cbd89e58cdd97bb07737c51a2986bc79aaa8ee5ba43c7f68`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `3d8a81982b4f829d70cfe308da94a0ea170596404cff190126f748872767cb23`; of this copy: `61d7fc3ba7c56b319e74ea9ee40ff19abae77e5facbff1e119e130f55191b876`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and where no path is given the output goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `d45a0f77245fbeebbae7390ff82c8e910eb7988f04dd1c74a163f054563e2cc5`; of this copy: `6f6c06f476f727d9cbd89e58cdd97bb07737c51a2986bc79aaa8ee5ba43c7f68`.
