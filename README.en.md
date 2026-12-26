# PCFAlephOmega4

[中文](README.md) | [English](README.en.md)

This Lean 4 and Mathlib formalization of PCF theory proves Shelah's cardinal bound. **If $\aleph_\omega$ is a strong limit, then $2^{\aleph_\omega}<\aleph_{\omega_4}$.**

```lean
import PcfProject

#check PcfProject.two_power_alephOmega_lt_alephOmega4
#print axioms PcfProject.two_power_alephOmega_lt_alephOmega4
```

The recorded audit lists only `propext`, `Classical.choice` and `Quot.sound`. The sources contain no `sorry`, `admit`, `native_decide`, `sorryAx` or project-level `axiom`.

## Notation

`targetAlephOmega` denotes $\aleph_\omega$, `targetIndexOmega4` the initial ordinal $\omega_4$ and `targetAlephOmega4` the cardinal $\aleph_{\omega_4}$. The strong-limit condition is the hypothesis of `targetConditionalStatement`.

## Proof structure

| Modules | Role |
|---|---|
| CardinalArithmetic, IdealProduct, TcfScale | Cardinal notation, products modulo ideals and true cofinality |
| CanonicalProduct, CanonicalPcf, CofinalCore | Canonical representations, PCF spectra and cofinal cores |
| Generators, PcfGeneratorConstruction, PcfTransitiveGenerators | Construction, directedness and transitive generators |
| Stationary, StationaryIdeal, LocalRank, RankClosureConstruction | Club guessing, the nonstationary ideal and local rank closure |
| PcfCharacteristicModels, PcfContinuumBridge | Counting characteristic models and bounding $\aleph_\omega^{\aleph_0}$ |
| PcfTransitiveApplications | Strong-limit tail construction and final inequality |

See [TROPHIES.md](TROPHIES.md) for precise hypotheses and dependencies, [ProofNaming.md](ProofNaming.md) for conventions and [ProofNamingBaseline.md](ProofNamingBaseline.md) for migration metrics.

## Reproduction

The project pins Lean and Mathlib to v4.37.1. Install elan and Python 3.

```text
lake exe cache get
lake build
python scripts/replay.py PcfProject
```

The build compiles `PcfProject.lean` and its dependencies. `PcfProject.AxiomAudit` audits the nine public results listed in [TROPHIES.md](TROPHIES.md). The replay script checks all compiled modules with `leanchecker`, then exports the project theorems, including private ones, and their dependencies to the independent Lean4Lean kernel. CI also checks the transitive axioms of the main theorem.

The public repository contains Lean sources, Lake configuration, documentation and CI. Build output, local logs, drafts and daily notes stay outside version control.

## License

[Apache License 2.0](LICENSE)
