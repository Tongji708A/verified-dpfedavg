import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace VerifiedDPFedAvg.PerLayerEqualNormAllocation

/-- Scaling the equal per-layer squared share `S² / L` by the layer count
recovers the total squared budget `S²`. -/
theorem L_mul_per_layer_share_eq_S_sq
    {L : ℕ} (hL : 0 < L) (S : ℝ) :
    (L : ℝ) * (S ^ 2 / (L : ℝ)) = S ^ 2 := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hL
  field_simp [hL0]

/-- Summing the constant per-layer squared share over all `L` layers equals `S²`. -/
theorem sum_equal_layer_shares_eq_S_sq
    {L : ℕ} (hL : 0 < L) (S : ℝ) :
    Finset.univ.sum (fun _ : Fin L => S ^ 2 / (L : ℝ)) = S ^ 2 := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hL
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  field_simp [hL0]

/-- McMahan et al., Section 2.2: equal per-layer clips of `S / √L` conserve the
total squared `L₂` budget. If every layer's clipped squared norm is at most
`S² / L`, their sum over `L` layers is at most `S²`. -/
theorem per_layer_squared_clips_sum_to_at_most_S_sq
    {L : ℕ} (hL : 0 < L) (S : ℝ) (sq_norm : Fin L → ℝ)
    (hclip : ∀ l : Fin L, sq_norm l ≤ S ^ 2 / (L : ℝ)) :
    Finset.univ.sum sq_norm ≤ S ^ 2 := by
  calc
    Finset.univ.sum sq_norm
        ≤ Finset.univ.sum (fun _ : Fin L => S ^ 2 / (L : ℝ)) :=
          Finset.sum_le_sum fun l _ => hclip l
    _ = S ^ 2 := sum_equal_layer_shares_eq_S_sq hL S

end VerifiedDPFedAvg.PerLayerEqualNormAllocation
