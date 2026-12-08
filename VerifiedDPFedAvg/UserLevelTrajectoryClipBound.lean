import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace VerifiedDPFedAvg.UserLevelTrajectoryClipBound

/-- Scalar stand-in for user-level whole-trajectory `L₂` clipping:
the update norm `nrm` is left unchanged when it is at most the clip level `S`,
and is scaled onto `S` otherwise. -/
noncomputable def clippedNorm (nrm S : ℝ) : ℝ :=
  nrm / max 1 (nrm / S)

/-- Identity on unclipped updates: a nonnegative norm at most `S` is unchanged. -/
theorem clippedNorm_eq_self_of_le
    {nrm S : ℝ} (hn : 0 ≤ nrm) (hS : 0 < S) (hle : nrm ≤ S) :
    clippedNorm nrm S = nrm := by
  have hratio : nrm / S ≤ 1 := (div_le_one₀ hS).2 hle
  have _ : 0 ≤ nrm := hn
  unfold clippedNorm
  rw [max_eq_left hratio, div_one]

/-- A norm at least `S` is scaled exactly onto the clip level. -/
theorem clippedNorm_eq_S_of_ge
    {nrm S : ℝ} (hS : 0 < S) (hge : S ≤ nrm) (hpos : 0 < nrm) :
    clippedNorm nrm S = S := by
  have hS_ne : S ≠ 0 := ne_of_gt hS
  have hnrm_ne : nrm ≠ 0 := ne_of_gt hpos
  have hratio : 1 ≤ nrm / S := (one_le_div₀ hS).2 hge
  unfold clippedNorm
  rw [max_eq_right hratio]
  field_simp [hS_ne, hnrm_ne]

/-- User-level whole-trajectory clipping never exceeds `S`, and preserves updates already inside the ball. -/
theorem user_level_clipped_norm_never_exceeds_S_and_preserves_small_updates
    {nrm S : ℝ} (hn : 0 ≤ nrm) (hS : 0 < S) :
    (nrm ≤ S → clippedNorm nrm S = nrm) ∧
    ((S ≤ nrm ∧ 0 < nrm) → clippedNorm nrm S = S) ∧
    clippedNorm nrm S ≤ S := by
  refine ⟨fun hle => clippedNorm_eq_self_of_le hn hS hle,
    fun h => clippedNorm_eq_S_of_ge hS h.1 h.2, ?_⟩
  by_cases hle : nrm ≤ S
  · rw [clippedNorm_eq_self_of_le hn hS hle]
    linarith
  · have hgt : S < nrm := lt_of_not_ge hle
    have hpos : 0 < nrm := lt_trans hS hgt
    rw [clippedNorm_eq_S_of_ge hS (le_of_lt hgt) hpos]

end VerifiedDPFedAvg.UserLevelTrajectoryClipBound
