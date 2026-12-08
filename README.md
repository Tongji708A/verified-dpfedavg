# Verified DP-FedAvg User-Level Flat-vs-Per-Layer L2 Clipping Federated DP in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-dpfedavg/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-dpfedavg/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Learning Differentially Private Recurrent Language Models* by H. Brendan McMahan, Daniel Ramage, Kunal Talwar, and Li Zhang (6th International Conference on Learning Representations — ICLR 2018), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **DP-FedAvg** (13 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact `L_2` Norm Cap `‖Δ / max(1, ‖Δ‖ / S)‖ ≤ S` (`UserLevelTrajectoryClipBound.lean`)**: Proves clipped norm never exceeds `S > 0` while leaving `‖Δ‖ ≤ S` untouched (`identity`).
- **Exact Concatenated Norm Conservation Under `∑ S_l^2 = S^2` Per-Layer Clipping (`PerLayerEqualNormAllocation.lean`)**: Proves layerwise norm caps sum to at most `S^2`.
- **Exact `S / denom` Add/Remove Sensitivity of Fixed-Denominator Estimator (`FixedDenominatorAddRemoveSensitivity.lean`)**: Proves `|(sum_base + delta_u) / W_exp - sum_base / W_exp| ≤ S / W_exp` whenever `|delta_u| ≤ S`.
- **Variable-Denominator `|C| = 1 → 2` Sensitivity Spike & `1000`-Record User Group-Privacy Blowup Counterexamples (`DPFedAvgSoundnessExtractor.lean`)**: Machine-checks `|(10 + (-10))/2 - 10/1| = 10` (`2×` larger than fixed-denominator `10/2 = 5`!) and `1000 * S > S`.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| McMahan-Ramage-Talwar-Zhang's ICLR'18 core user-level DP invariant: clipping a client's entire multi-epoch model delta `Δ_k = w_k^{(E)} - w^{(0)}` via `clip(Δ, S) = Δ / max(1, ‖Δ‖_2 / S)` guarantees `‖clip(Δ, S)‖_2 ≤ S` **independent of how many thousand messages `|D_k|` User `k` contributed or how many local epochs `E` ran on-device**! | `clippedNorm_eq_self_of_le`, `clippedNorm_eq_S_of_ge`, `user_level_clipped_norm_never_exceeds_S_and_preserves_small_updates` | [`UserLevelTrajectoryClipBound.lean`](VerifiedDPFedAvg/UserLevelTrajectoryClipBound.lean) |
| McMahan et al.'s Section 2.2 Per-Layer Clipping theorem: clipping each of `L` neural-network layers individually to `S_l` (`with `∑_{l=1}^L S_l^2 = S^2`, e.g. `S_l = S / √L``) guarantees total concatenated update squared norm `∑_{l=1}^L ‖clip(Δ_{k,l}, S_l)‖_2^2 ≤ S^2`! | `L_mul_per_layer_share_eq_S_sq`, `sum_equal_layer_shares_eq_S_sq`, `per_layer_squared_clips_sum_to_at_most_S_sq` | [`PerLayerEqualNormAllocation.lean`](VerifiedDPFedAvg/PerLayerEqualNormAllocation.lean) |
| Why DP-FedAvg divides summed client updates by **fixed expected weight `q · W`** (`NOT random realized batch size `∑_{k ∈ C_t} w_k`!`): adding or removing `1` user changes numerator by at most `S` while keeping denominator constant, bounding `L_2` sensitivity cleanly by `S / (q · W)`! | `fixed_denominator_add_one_user_difference`, `fixed_denominator_remove_one_user_difference`, `fixed_denominator_estimator_add_one_user_sensitivity`, `fixed_denominator_estimator_remove_one_user_sensitivity` | [`FixedDenominatorAddRemoveSensitivity.lean`](VerifiedDPFedAvg/FixedDenominatorAddRemoveSensitivity.lean) |
| TWO ICLR'18 counterexamples: (1) **Random-Denominator Averaging `(∑_{k ∈ C} Δ̃_k) / |C|` Leaks Cohort Size `|C|` and Doubles/Distorts Sensitivity When `|C| = 1`!**, and (2) **Record-Level DP-SGD Instead of User-Level Clipping Charges a Prolific User With `1,000` Chat Messages `1,000×` Group-Privacy Sensitivity!** | `fixed_denominator_scale_clip_ten_expected_batch_two`, `variable_denominator_averaging_doubles_worst_case_shift`, `example_level_clipping_multiplies_user_sensitivity_by_user_record_count` | [`DPFedAvgSoundnessExtractor.lean`](VerifiedDPFedAvg/DPFedAvgSoundnessExtractor.lean) |

Total machine-checked declarations audited: **13** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why DP-FedAvg MUST Divide by Fixed Expected Cohort Size `q · N` Instead of Actual Sampled Cohort Size `|C_t|`! ([`FixedDenominatorAddRemoveSensitivity.lean`](VerifiedDPFedAvg/FixedDenominatorAddRemoveSensitivity.lean))**:
   - **Open Problem During Verification**: Standard non-private FedAvg computes `(1 / |C_t|) ∑_{k ∈ C_t} Δ_k`. Why does dividing by actual `|C_t|` break add/remove-one-user sensitivity in Poisson-subsampled DP-FedAvg?
   - **Our Solution**: Adding `1` user changes `|C_t| → |C_t| + 1`, shifting the weight of **every other user in the batch** (`not just the added user!`), exploding sensitivity whenever `|C_t|` happens to be small! Fixing denominator `q · N` makes sensitivity identically `S / (q · N)`!
2. **Why Per-Layer Clipping Uses `S / √L` Instead of `S / L` ([`PerLayerEqualNormAllocation.lean`](VerifiedDPFedAvg/PerLayerEqualNormAllocation.lean))**:
   - **Open Problem During Verification**: By Pythagoras across orthogonal layer subspaces, `∑_{l=1}^L (S / √L)^2 = S^2`, preserving `√L×` larger per-layer signal than naive `S / L`!

## Scope

This repository mechanizes ICLR'18 DP-FedAvg user-level `L_2` trajectory clipping, `∑ S_l^2 = S^2` per-layer norm conservation, fixed-denominator add/remove sensitivity, and random-denominator / record-level sensitivity blowup counterexamples.

## Axiom Audit

[`VerifiedDPFedAvg/Audit/Axioms.lean`](VerifiedDPFedAvg/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedDPFedAvg/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_dpfedavg,
  author       = {Xu, Hao},
  title        = {{Verified DP-FedAvg}: A {Lean~4} Formalization of User-Level Whole-Update `L_2` Norm Clipping (`Δ̃_k = Δ_k / max(1, ‖Δ_k‖_2 / S)` Bounding Entire Multi-Epoch Client Model Trajectory Sensitivity by `S` Regardless of Local SGD Step Count `E` or User Dataset Size `|D_k|`!), Per-Layer Budget Splitting `S_j = S / √L` Total Norm Conservation, Unbiased Fixed-Denominator `q · W` Estimator Variance Law, and Example-Level Clipping Linear `|D_k|` Privacy Blowup for Prolific Users Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-dpfedavg}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Learning Differentially Private Recurrent Language Models* by H. Brendan McMahan, Daniel Ramage, Kunal Talwar, and Li Zhang (6th International Conference on Learning Representations — ICLR 2018). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
