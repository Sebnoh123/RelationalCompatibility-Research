# Relational Compatibility Framework

**Sharp interaction thresholds and structural costs of thermally masked information**

Independent, curiosity-driven, AI-assisted research. This is a mathematical research artifact, not a peer-reviewed publication. It contains a standalone machine-checkable development of exact fixed-marginal pure-state encoding capacity and interaction-limited orthogonality. See [the theorem guide](THEOREMS.md) for precise scope and literature context.

## A note from the project initiator

This project originated from my curiosity about the nature of time, information, physical interactions and quantum observation.

I do not present myself as an expert in mathematics or theoretical physics. My contribution primarily consists of describing my intuitions about the physical world, questioning existing explanations, and exploring possible relationships between concepts.

The mathematical development, formalization and documentation have been conducted with extensive assistance from artificial intelligence, including ChatGPT and Codex. The principal mathematical results have subsequently been subjected to machine verification using Lean.

I am making this research available because its results deserve examination, regardless of the unconventional process through which they were developed.

I welcome independent verification, criticism, corrections and further investigation. The project makes no claim of confirmed originality, experimental validation or a new fundamental theory of physics.

— **Sebnoh123**, project initiator and conceptual contributor

## Results in brief
- Exact capacity for a class of countable thermal spectra: the maximum number of orthogonal pure-state records with both prescribed marginals is the integer part of the product of ground-shifted partition functions.
- A sharp per-vertex relative phase threshold for a finite graph to produce perfectly distinguishable records, with a constructive finite-tree converse.
- A matching leading-order minimum connectivity law, explicit finite witness bounds, and an exact positivity threshold for the asymptotic zero-error rate.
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

The audit traverses compiled declarations and accepts only standard axioms propext, Classical.choice and Quot.sound. It is not a certification of originality, interpretation, or experimental physics. The package uses Lean 4.28.0 and a pinned Mathlib dependency. The initial standalone proof export passed a clean build and audit of 806 compiled project declarations, followed by kernel replay. The final publication snapshot should be checked again after packaging. See the accompanying workflow for exact dependency cache commands.

## Limitations
These are zero-error results in the stated encoding and control model; they are not general constraints on approximate communication, arbitrary measurements, or time. Local indistinguishability is not a claim of security against cooperating parties. Optimal total graph order and the full exact supercritical rate remain open. No independent review or experimental validation has been obtained.

## Reuse and attribution

The original Lean proof code and verification tooling are available under the [MIT License](LICENSE); original explanatory text is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Both allow commercial reuse under their respective terms. See [licensing and attribution](LICENSING.md) for scope, third-party rights and suggested credit.

Suggested scholarly credit: **Sebnoh123, Relational Compatibility Framework — Sharp interaction thresholds and structural costs of thermally masked information**, with the release version and permanent archive identifier when available. AI assistance is disclosed above.
