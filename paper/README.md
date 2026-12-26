# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact verification, structural enumeration, and receipt auditing for Gardner's minimum no-3-in-a-line problem on (4k + 3) x (4k + 3) boards. | Section 5 | 1 s |
| `paper/figures/make_box_and_covers.py` | Generate Figure 3: Square bounding-box obstruction and exact B_7 (k=1) 4x4 cover taxonomy. | not named in the text | 2 s |
| `paper/figures/make_coeff_and_puncture.py` | Generate Figure 2: Alon closed-form orbits vs balanced zero & punctured-grid Lagrange mechanism. | not named in the text | 2 s |
| `paper/figures/make_hero_queens_4k3.py` | Generate the 3-panel hero banner for queens-placement-4k-plus-3 (300 DPI). | not named in the text | 2 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-13-v6 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `lean-inputs/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `eef15a956bfb821b1f4e676040f15bf7dc7534fcc50f49982d59443c7727bacb`; of this copy: `a9b8461d2c64741df4cd59f09f9cc21a6f7671019825baebc4a6fb3db48f8680`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `6f4887986dcb16e110e8de210d46ecaa0e8cad947b6be85add57737f9bf8101e`; of this copy: `0e5787e944ba58a40f8083cd337f54e7f646b40898e2551ba2c0c29810965a27`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `ab3f9c18bde28121606683b78ac6a2ffb5a235e312a497702cdaa1caf47c159f`; of this copy: `a9b8461d2c64741df4cd59f09f9cc21a6f7671019825baebc4a6fb3db48f8680`.
