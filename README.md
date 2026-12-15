# Relational Compatibility Framework

**Sharp interaction thresholds and structural costs of thermally masked information**

Latest mathematical revision: Exact Finite-Degree Interaction Thresholds.

Archived mathematical release v1.1.0 (14 December 2026): [version DOI 10.5281/zenodo.25174433](https://doi.org/10.5281/zenodo.25174433) · [project-wide DOI 10.5281/zenodo.25174432](https://doi.org/10.5281/zenodo.25174432). See the [expanded references and attribution guide](REFERENCES.md). The archival release and its proofs are unchanged by this documentation revision.

Independent, curiosity-driven, AI-assisted research. This is a mathematical research artifact, not a peer-reviewed publication. It contains a standalone machine-checkable development of exact fixed-marginal pure-state encoding capacity and interaction-limited orthogonality. See [the theorem guide](THEOREMS.md) for precise scope and literature context.

## A note from the project initiator

This project originated from my curiosity about the nature of time, information, physical interactions and quantum observation.

I do not present myself as an expert in mathematics or theoretical physics. My contribution primarily consists of describing my intuitions about the physical world, questioning existing explanations, and exploring possible relationships between concepts.

The mathematical development, formalization and documentation have been conducted with extensive assistance from artificial intelligence, including ChatGPT and Codex. The principal mathematical results have subsequently been subjected to machine verification using Lean. A subsequent AI-assisted research assessment (using Astra) proposed the exact finite-degree criterion; the mathematical argument was reconstructed and formalized in Lean during subsequent development.

I am making this research available because its results deserve examination, regardless of the unconventional process through which they were developed.

I welcome independent verification, criticism, corrections and further investigation. The project makes no claim of confirmed originality, experimental validation or a new fundamental theory of physics.

— **Sebnoh123**, project initiator and conceptual contributor

## Results in brief
- Exact capacity for a class of countable thermal spectra: the maximum number of orthogonal pure-state records with both prescribed marginals is the integer part of the product of ground-shifted partition functions.
- A sharp per-vertex relative phase threshold for perfectly distinguishable records in the stated sector-phase model, with a constructive finite-tree converse.
- An exact feasibility criterion at every maximum-degree cap: degree zero is impossible, degree one has an attainable threshold when feasible, and degree caps at least two have strictly excluded finite thresholds. The formula also identifies caps for which no budget suffices.
- Explicit finite witness depth and order bounds, a matching leading-order minimum-degree law, and an exact positivity threshold for the unrestricted-degree asymptotic zero-error rate.
- An arithmetic specialization for logarithmic energy spectra involving the Riemann zeta function; no claim about the Riemann hypothesis.

## Reproduce
Use elan with the pinned Lean toolchain. From the repository root:

```sh
sha256sum --strict --check SHA256SUMS
lake exe cache get
lake build
lake env lean verification/Audit.lean
lake env leanchecker -v RelationalCompatibility
```

The audit traverses compiled declarations and accepts only standard axioms propext, Classical.choice and Quot.sound. It is not a certification of originality, interpretation, or experimental physics. The package uses Lean 4.28.0 and a pinned Mathlib dependency. The initial mathematical development passed an audit of 806 compiled project declarations; the extended development passed a clean build, audit of 873 declarations and kernel replay. The standalone archived v1.1.0 export passed its [verification run](https://github.com/Sebnoh123/RelationalCompatibility-Research/actions/runs/49200702209) at commit `489e375b979c1adb9f2cc328f394917899e40896` (3,008 build jobs; audit of 873 declarations; successful kernel replay). For any subsequent revision, consult its own Actions run. These automated checks are not independent human peer review. See the accompanying workflow for exact dependency cache commands.

## Limitations
These are zero-error results in the stated encoding and control model; they are not general constraints on approximate communication, arbitrary measurements, or time. Local indistinguishability is not a claim of security against cooperating parties. Optimal total graph order and the full exact supercritical rate remain open. An AI-assisted research assessment informed the mathematical development and literature comparisons; no independent human peer review or experimental validation has been obtained.

## Reuse and attribution

The original Lean proof code and verification tooling are available under the [MIT License](LICENSE); original explanatory text is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Both allow commercial reuse under their respective terms. See [licensing and attribution](LICENSING.md) for scope, third-party rights and suggested credit.

Suggested scholarly credit: **Sebnoh123, Relational Compatibility Framework — Sharp interaction thresholds and structural costs of thermally masked information**, with the release version and permanent archive identifier above. AI assistance is disclosed above.
