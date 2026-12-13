import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Identification of the R49 variational budget. Interior attainment matters:
using a nonattained supremum would lose the equality case of nonvanishing. -/

namespace RelationalCompatibility
noncomputable section

def criticalBudget (L : ℝ) : ℝ :=
  2 * sSup ((fun x => (L - x) * Real.sinh x) '' Set.Icc 0 L)

/-- For L > 0 the variational budget is attained strictly inside [0,L],
at the unique real solution of x + tanh x = L. -/
theorem criticalBudget_attained {L : ℝ} (hL : 0 < L) :
    ∃ x ∈ Set.Ioo 0 L, x + Real.tanh x = L ∧
      criticalBudget L = 2 * (L - x) * Real.sinh x ∧
      ∀ y : ℝ, y + Real.tanh y = L → y = x := by
  let f : ℝ → ℝ := fun x => (L - x) * Real.sinh x
  have hc : Continuous f := (continuous_const.sub continuous_id).mul Real.continuous_sinh
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hL.le) hc.continuousOn
  have hmid : 0 < f (L / 2) := mul_pos (by linarith) (Real.sinh_pos_iff.mpr (by linarith))
  have hfx := hmid.trans_le (isMaxOn_iff.mp hmax (L / 2) ⟨by linarith, by linarith⟩)
  have hx₀ : 0 < x := lt_of_le_of_ne hx.1 (by rintro rfl; simp [f] at hfx)
  have hxL : x < L := lt_of_le_of_ne hx.2 (by rintro rfl; simp [f] at hfx)
  have hgreat : IsGreatest (f '' Set.Icc 0 L) (f x) :=
    ⟨⟨x, hx, rfl⟩, fun _ ⟨y, hy, he⟩ => he ▸ isMaxOn_iff.mp hmax y hy⟩
  have hder : HasDerivAt f (-1 * Real.sinh x + (L - x) * Real.cosh x) x := by
    simpa [f] using (((hasDerivAt_id x).const_sub L).mul (Real.hasDerivAt_sinh x))
  have hzero := (hmax.isLocalMax (Icc_mem_nhds hx₀ hxL)).hasDerivAt_eq_zero hder
  have ht : Real.tanh x = L - x := by
    rw [Real.tanh_eq_sinh_div_cosh, div_eq_iff (Real.cosh_pos x).ne']
    linarith only [hzero]
  have hroot : x + Real.tanh x = L := by linarith
  refine ⟨x, ⟨hx₀, hxL⟩, hroot, ?_, ?_⟩
  · change 2 * sSup (f '' Set.Icc 0 L) = _
    rw [hgreat.csSup_eq, mul_assoc]
  · have hmono : StrictMono (fun y : ℝ => y + Real.tanh y) := by
      intro a b hab
      apply add_lt_add hab
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
        div_lt_div_iff₀ (Real.cosh_pos a) (Real.cosh_pos b)]
      have h := Real.sinh_pos_iff.mpr (sub_pos.mpr hab)
      rw [Real.sinh_sub] at h
      linarith only [h]
    exact fun y hy => hmono.injective (hy.trans hroot.symm)

#print axioms criticalBudget_attained

end
end RelationalCompatibility
