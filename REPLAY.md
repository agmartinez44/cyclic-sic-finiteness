# Reproduce the checks

This repository contains one project proof, [BoundedFlat.lean](BoundedFlat.lean), and a separate [replay program](KernelReplay.lean). No project binaries or numerical data are needed. Python uses only its standard library.

## 1. Check what you downloaded

Use a fresh checkout or extract the entire archive, including the two dotfiles. A short directory name helps on Windows. From the directory containing [verify.py](verify.py), run the following with Python 3.9 or later. Substitute `python3` or `py -3` as appropriate.

```sh
python verify.py --files-only
```

Expect 20 hashes plus the archived reports. This step does not run Lean. Standard tools such as `sha256sum -c SHA256SUMS` can check the [manifest](SHA256SUMS) directly. Hashes detect changes relative to a trusted copy. They cannot authenticate the publisher. The proof's SHA-256 also appears on page 12 of the [paper](boundedness.pdf#page=12).

## 2. Get the pinned dependencies

Install Git and a full Lean distribution, including Lake, headers and native libraries. [Elan](https://github.com/leanprover/elan) can select the [specified toolchain](lean-toolchain), or put the complete [Lean 4.24.0 release](https://github.com/leanprover/lean4/releases/tag/v4.24.0) on PATH. The [Lake project](lakefile.toml) and [manifest](lake-manifest.json) pin Mathlib and eight further Git dependencies. Leave the pins in place. Allow disk space and network access for the repositories and official precompiled libraries.

```sh
lake --version
lake exe cache get
```

A missing `lean/lean.h` while building the cache helper indicates an incomplete toolchain. Check which installation provides Lake. A failed download leaves setup unfinished. A successful download still leaves the proof to check.

## 3. Verify the source and replay the compiled proof

```sh
python verify.py
```

The script checks each dependency HEAD and its tracked files, confirms the pinned Lean commit, runs Lean from source, then compares every one of the 164 ordered reports against the declarations in that source. Each lists only `propext`, `Classical.choice` and `Quot.sound`. See [the recorded output](evidence/declarations.log). The main theorem is `WH10.geometric_boundedness`.

A separate Lean process then reads the newly generated object file. It imports the libraries, rejects new project axioms and uses [Lean.Environment.replay](https://github.com/leanprover/lean4/blob/v4.24.0/src/Lean/Replay.lean) to resubmit the declarations. It checks their types and the presence of four target theorems. The [recorded result](evidence/kernel.log) has 849 entries, including 638 theorem entries and zero skips. Any mismatch exits unsuccessfully. Each run keeps its new object in a distinct ignored folder under `.lake/`. Only use trusted libraries and locally generated object files.

For a direct source check without the Python comparisons or second pass, run this single line after setup.

```sh
lake env lean -t0 -j1 -s65536 -DwarningAsError=true -DsynthInstance.maxHeartbeats=160000 BoundedFlat.lean
```

## What this checks

The proof file imports 29 Mathlib modules directly. Earlier source comments name development notes and modules. Their contents are not required as additional inputs. The logs came from a local Windows run using Lean 4.24.0, pinned checkouts and official prebuilt dependencies. Both passes use the same kernel. The script does not authenticate the toolchain, untracked library files or prebuilt objects. Keep the environment clean. The [GitHub workflow](https://github.com/agmartinez44/cyclic-sic-finiteness/actions/workflows/lean.yml) runs the full verifier on Ubuntu for pushes and pull requests to main. The badge reports the latest main run. The workflow itself is outside the 20-file release manifest. Both runs use the same Lean kernel implementation.

The [statement map](REVIEW.md) explains where a human reader can challenge the definitions, the identification with the published conjecture, the exposition and the literature comparison.

## Build the paper separately

Copy just [boundedness.tex](boundedness.tex) to an empty folder. Its bibliography is embedded. Run `tectonic boundedness.tex` with the necessary TeX resources available. The tested build used Tectonic 0.17.0, a populated cache, the environment variable `SOURCE_DATE_EPOCH=1797465600` and the command below. Different resources or timestamps can change PDF bytes.

```sh
tectonic --untrusted --only-cached --keep-logs --keep-intermediates boundedness.tex
```
