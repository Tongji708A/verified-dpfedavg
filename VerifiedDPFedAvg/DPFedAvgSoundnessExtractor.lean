import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

namespace VerifiedDPFedAvg.DPFedAvgSoundnessExtractor

/-- Fixed-denominator scale at clip `S = 10` and expected batch `W_exp = 2` is `5`. -/
lemma fixed_denominator_scale_clip_ten_expected_batch_two :
    (10 : ℚ) / 2 = 5 := by
  norm_num

/-- Variable-denominator `1/|C|` averaging at clip `S = 10` and expected batch `W_exp = 2`:
cohort `C` has one user with update `10`, and neighbor `C'` adds a user with update `-10`.
The average jumps from `10 / 1 = 10` to `(10 + (-10)) / 2 = 0`, a shift of `10`, which is
twice the fixed-denominator scale `S / W_exp = 10 / 2 = 5`. -/
theorem variable_denominator_averaging_doubles_worst_case_shift :
    |(10 + (-10) : ℚ) / 2 - 10 / 1| = 2 * (10 / 2) := by
  norm_num

/-- Example-level clipping charges one clip per record: a user with `1000` records moves the
sum by `1000 * 10`, strictly more than a single clip of `10`. -/
theorem example_level_clipping_multiplies_user_sensitivity_by_user_record_count :
    (1000 : ℕ) * 10 = 1000 * 10 ∧ 1000 * 10 > 10 := by
  decide

end VerifiedDPFedAvg.DPFedAvgSoundnessExtractor
