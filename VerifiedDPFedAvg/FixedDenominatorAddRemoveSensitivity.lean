import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace VerifiedDPFedAvg.FixedDenominatorAddRemoveSensitivity

/-- Adding one user changes the fixed-denominator estimator by exactly
`delta_u / W_exp`. -/
lemma fixed_denominator_add_one_user_difference
    {sum_base delta_u W_exp : ℝ} (hW : W_exp ≠ 0) :
    (sum_base + delta_u) / W_exp - sum_base / W_exp = delta_u / W_exp := by
  field_simp [hW]
  linarith

/-- Removing one user changes the fixed-denominator estimator by exactly
`-delta_u / W_exp`. -/
lemma fixed_denominator_remove_one_user_difference
    {sum_with delta_u W_exp : ℝ} (hW : W_exp ≠ 0) :
    (sum_with - delta_u) / W_exp - sum_with / W_exp = -delta_u / W_exp := by
  field_simp [hW]
  linarith

/-- McMahan et al.: with a fixed positive expected weight `W_exp`, adding one
clipped user update of magnitude at most `S` moves the estimator by at most
`S / W_exp`. -/
theorem fixed_denominator_estimator_add_one_user_sensitivity
    {sum_base delta_u S W_exp : ℝ}
    (hdelta : |delta_u| ≤ S) (hW : 0 < W_exp) :
    |(sum_base + delta_u) / W_exp - sum_base / W_exp| ≤ S / W_exp := by
  have hW_ne : W_exp ≠ 0 := ne_of_gt hW
  rw [fixed_denominator_add_one_user_difference hW_ne, abs_div, abs_of_pos hW]
  exact div_le_div_of_nonneg_right hdelta (le_of_lt hW)

/-- The same `S / W_exp` bound holds when one clipped user is removed. -/
theorem fixed_denominator_estimator_remove_one_user_sensitivity
    {sum_with delta_u S W_exp : ℝ}
    (hdelta : |delta_u| ≤ S) (hW : 0 < W_exp) :
    |(sum_with - delta_u) / W_exp - sum_with / W_exp| ≤ S / W_exp := by
  have hW_ne : W_exp ≠ 0 := ne_of_gt hW
  rw [fixed_denominator_remove_one_user_difference hW_ne, abs_div, abs_neg,
    abs_of_pos hW]
  exact div_le_div_of_nonneg_right hdelta (le_of_lt hW)

end VerifiedDPFedAvg.FixedDenominatorAddRemoveSensitivity
