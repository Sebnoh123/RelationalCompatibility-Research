import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RelationalCompatibility

/-- R40 scalar feasibility criterion for the printed sine threshold D.
This includes gh = 1/2, but does not assert that a cancelling phase exists. -/
theorem twoBlock_threshold_le_one_iff {g h : ℝ} (hg : 1 / 2 < g) (hg' : g < 1)
    (hh : 1 / 2 < h) (hh' : h < 1) :
    (2 * g - 1) * (2 * h - 1) / (4 * g * (1 - g) * h * (1 - h)) ≤ 1 ↔ g * h ≤ 1 / 2 := by
  have hg₀ : 0 < g := by linarith
  have hh₀ : 0 < h := by linarith
  have hd : 0 < 4 * g * (1 - g) * h * (1 - h) :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hg₀) (sub_pos.mpr hg')) hh₀) (sub_pos.mpr hh')
  have hfactor : 0 < 1 - 2 * (1 - g) * (1 - h) := by
    nlinarith only [mul_pos (sub_pos.mpr hg) (sub_pos.mpr hh'), hh]
  have hid : 4 * g * (1 - g) * h * (1 - h) - (2 * g - 1) * (2 * h - 1) =
      (1 - 2 * (g * h)) * (1 - 2 * (1 - g) * (1 - h)) := by ring
  rw [div_le_iff₀ hd, one_mul, ← sub_nonneg, hid, mul_nonneg_iff_of_pos_right hfactor]
  constructor <;> intro H <;> linarith

#print axioms twoBlock_threshold_le_one_iff

end RelationalCompatibility
