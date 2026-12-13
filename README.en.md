# Formalizing open problems across mathematics

[中文](README.md) | [English](README.en.md)

This independent Lean 4 collection organizes definitions, partial results, counterexamples and complete proofs by paper and question number. Proof status, the current literature and claims of priority are tracked separately.

## [IdealSpectra](OpenProblemFormalizations/IdealSpectra/README.md)

Benhamou, *Scales in the Point Spectrum*, arXiv:2603.00305v1, Questions 3.17–3.18. The checked material includes the N02 contradiction using three test objects, ideal properties, the exact cohesive class, equivalence of two Tukey map definitions on arbitrary preorders and the countable boundary lemma for N04. General N04 remains open here. Priority and external review of N02 are pending.

A rectangular cohesive class has a uniform representative exactly when its two factors are Tukey comparable. The reductions to the factors imply directedness of the candidate. This consequence of N02 leaves N04 and priority unchanged.

## [IdealWebs](OpenProblemFormalizations/IdealWebs/CrossingGauge.lean)

Hernández-Hernández, Hrušák and Rivas-González, *The bounded topology*, Conjecture 4.14. The proofs cover increasing hereditary layers, finite selection, active crossing rows, ideal closure and finiteness of the infinite rows in a bounded set. Under the abstract row gauge hypotheses the family of finite sets supported on one row is a web. Its finite-coordinate approximation contains a full transversal countable sun and hence fails to be a web.

The E05 counterexample is under review. Remaining steps include constructing the finite-cost submeasure, identifying Cantor closure with finite-coordinate approximation and thinning to exclude uncountable suns. External review is pending.

**Correction of 2026-09-26.** Global monotonicity of the former natural-valued gauge contradicts divergence along initial segments of infinite sets. `FiniteGaugeMonotone` requires monotonicity only for finite supersets. The witness `countingGauge` lacks the disjoint-block compression needed for E05. See the [verification scope](VERIFICATION_SCOPE.md).

## [CohenCoherence](OpenProblemFormalizations/CohenCoherence/CofinalGraphCover.lean)

Bannister, *Nonvanishing Higher Derived Limits without weak diamond*, Question 8.3. In a countable graph cover on a countable directed poset, one graph has a cofinal star neighborhood in every upper cone. Obtaining paths covering the common domain and proving Cohen preservation for two-dimensional coherent families remain unresolved.

## Verification

With Lean 4.30.0 and mathlib4 v4.30.0 run `lake build`, `lake env lean Check.lean` and `lake env lean Audit.lean`, or use `./verify.ps1`. Results appear in [verification/manifest.json](verification/manifest.json). R0/A1 remain in `InfinitaryCombinatorics`, a separate repository with no dependency here.
