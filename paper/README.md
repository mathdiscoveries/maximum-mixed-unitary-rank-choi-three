# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact and numerical verification script for `maximum-mixed-unitary-rank-choi-three`. | Sections 5, 8 | 1 s |
| `paper/figures/make_hero.py` | Generate Page-1 wide hero banner for `maximum-mixed-unitary-rank-choi-three`. | not named in the text | 2 s |
| `paper/figures/make_proof_architecture.py` | Generate proof and Lean 4 architecture DAG figure for `maximum-mixed-unitary-rank-choi-three`. | not named in the text | 1 s |
| `paper/figures/make_torus_regimes.py` | Generate 4-panel regime gallery for the torus modulus locus \|a + b z + c w\| = 1. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-21-v4 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `322d6d4444aba19bb8e9e064941ef7888086434304c99e119919d14403f569a8`; of this copy: `655882c65c34043fb448f19b411ba5d2fe599b940634c9bda80f37ee36167116`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
