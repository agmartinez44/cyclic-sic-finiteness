# Finiteness of cyclic Weyl–Heisenberg SICs outside dimension three

[![Lean proof](https://github.com/agmartinez44/cyclic-sic-finiteness/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/agmartinez44/cyclic-sic-finiteness/actions/workflows/lean.yml)

**Agustin Martinez** · December 2026 · Version 1.0.0

**Dimension three has a dial.** Turn one phase and you get infinitely many arrangements of nine quantum states with the same pairwise overlaps. For the standard cyclic shift and clock in any other fixed positive dimension, only finitely many such arrangements are possible.

A SIC in dimension *d* is a set of *d*² complex lines with squared overlap 1/(*d* + 1) between every two distinct lines. Here all the lines come from one starting line under the fixed shift and clock. The theorem concerns actual sets before any further symmetry identifications. It answers [Kopp and Lagarias, Conjecture 2.6](https://arxiv.org/html/2407.08048v4#S2.SS1). Finiteness allows zero solutions. General existence and the exact count up to equivalence in Conjecture 5.5 are separate questions.

- **See the example.** Open [the illustrated introduction](START-HERE.html) locally in a browser after downloading the files.
- **Read the proof.** [Paper](boundedness.pdf) · [Standalone TeX](boundedness.tex) · [Theorem map and related work](REVIEW.md)
- **Challenge the translation.** In [BoundedFlat.lean](BoundedFlat.lean), compare `WH10.Geometric` at line 3547 with `WH10.geometric_boundedness` at line 3622.
- **Reproduce the check.** The [instructions](REPLAY.md) cover the pinned environment, limitations and [checksums](SHA256SUMS). The [axiom reports](evidence/declarations.log) and [kernel replay](evidence/kernel.log) record successful local checks.

With Python 3.9+, Git and the complete Lean 4.24.0 toolchain, run these commands from the repository root. Lake fetches sizeable dependencies.

```sh
python verify.py --files-only
lake exe cache get
python verify.py
```

The first command checks saved files. The last checks the proof from source and replays its compiled declarations with the same Lean kernel.

## Credit and scrutiny

Agustin Martinez chose the problem, directed the project and requested verification. AI agents, including **Astra 6.3**, developed the argument, formalization, manuscript and checks. The checks are internal. [Liuning Peng’s dated manuscript](https://gist.github.com/Magicalliuning/e61f72af2e1474e2e7bf389f8df9084b/3f9d6b7c40ad8dc68e2b015877617bd3a13b23f5) has substantial overlap. The [comparison](REVIEW.md) explains the different scopes. No claim of priority or independent discovery is made.

## Citation and licenses

Agustin Martinez. *Finiteness of cyclic Weyl–Heisenberg SICs outside dimension three*. December 2026, version 1.0.0. [Citation metadata](CITATION.cff). When citing the formal result, include the declaration, [proof digest](SHA256SUMS) and commit you checked.

The paper, TeX source and documentation are available under [CC BY 4.0](LICENSE-CC-BY-4.0.txt). The Lean proof and verification software use the [Apache License 2.0](LICENSE-Apache-2.0.txt). See [LICENSE](LICENSE) for the scope of each.

## Feedback

To [report an issue](https://github.com/agmartinez44/cyclic-sic-finiteness/issues), give the version, section or declaration, the disputed step and a counterexample or short reproduction if available. For build failures include the operating system, Lean version, command and first error. Omit personal paths and credentials.
