# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact replay of every computed number in the fifth edition. | Sections 1, 2, 3, 4, 7 | 3 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |
| `paper/prior-work/correia-2026-check/mutate_check.py` | Mutation test of verify_correia.py: planted faults must be caught. | not named in the text | not run for this page |
| `paper/prior-work/correia-2026-check/verify_correia.py` | Exact-integer check of Correia's bound-5 S1 seeds for 7^43 and 7^45. | not named in the text | not run for this page; used by `prior-work/correia-2026-check/mutate_check.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
They need Python 3 and no other package.

A folder that the paper names is here inside `paper/`: `prior-work/correia-2026-check/` is `paper/prior-work/correia-2026-check/`.

These files belong to the edition 2026-12-21-v8 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `41db0e94822cf448e0444775943c5daa9386d697380eb42f0ad6e6bfa4a01991`; of this copy: `caf4ddbf458c6b8ced22523482f0d36fab10be35a51f60001e8851c1ff11b511`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `4c3ef57537a47bd909331f8a76f76e13b62bc6c62b9b482e0818e83cec93901b`; of this copy: `69622d294bdedc1609f08889258a3830f6d008ce9471d8ba78a580c5dff96dcf`.
