import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Scalar estimates for R49, for signed real angles in radians. -/

namespace RelationalCompatibility

/-- In the coordinate `r = exp (-x)`, the log amplification costs at most
the absolute angle divided by `2 sinh x`. This includes the zero angle. -/
theorem logAmplification_le {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    Real.arsinh (|Real.sin (θ / 2)| / Real.sinh x) ≤ |θ| / (2 * Real.sinh x) := by
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  calc
    _ ≤ |Real.sin (θ / 2)| / Real.sinh x := by
      apply Real.sinh_le_sinh.mp
      rw [Real.sinh_arsinh]
      exact Real.self_le_sinh_iff.mpr (div_nonneg (abs_nonneg _) hs.le)
    _ ≤ |θ / 2| / Real.sinh x := div_le_div_of_nonneg_right Real.abs_sin_le_abs hs.le
    _ = _ := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

/-- The R49 radius is invariant even at equality in the scalar budget.
Here `exp (-L)` is the activity modulus and `b` the spent incident budget.
No maximizer or graph-theoretic hypothesis is needed for this implication. -/
theorem budgetRadius {x L b : ℝ} (hx : 0 < x) (hb : b ≤ 2 * (L - x) * Real.sinh x) :
    Real.exp (-L) * Real.exp (b / (2 * Real.sinh x)) ≤ Real.exp (-x) := by
  have hs : 0 < 2 * Real.sinh x := mul_pos zero_lt_two (Real.sinh_pos_iff.mpr hx)
  have h : b / (2 * Real.sinh x) ≤ L - x := (div_le_iff₀ hs).mpr (by linarith only [hb])
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

#print axioms logAmplification_le
#print axioms budgetRadius

end RelationalCompatibility
