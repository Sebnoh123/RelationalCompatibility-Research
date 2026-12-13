import RelationalCompatibility.Branching
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! R57: a given branching degree satisfying the strict scalar test
admits a uniform positive decrement. Quantitative tree realization is
separate. No asymptotic result is asserted until these are combined. -/
namespace RelationalCompatibility.Branching
open Filter Set
open scoped Topology
noncomputable section

private theorem sinh_le_tangent' {y : ℝ} (hy : 0 ≤ y) : Real.sinh y ≤ y * Real.cosh y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hy
    Real.continuous_sinh.continuousOn (fun u _ => Real.hasDerivAt_sinh u)
  simp only [Real.sinh_zero, sub_zero, eq_div_iff hy.ne'] at he
  have hle := Real.cosh_le_cosh.mpr (show |c| ≤ |y| by
    simpa [abs_of_pos hc.1, abs_of_pos hy] using hc.2.le)
  nlinarith only [he, mul_nonneg hy.le (sub_nonneg.mpr hle)]

/-- Unlike select_degree, this theorem preserves the supplied degree.
The strict test is sufficient even with arbitrarily small positive slack. -/
theorem decrement_of_gap {L t : ℝ} {d : ℕ} (hL : 0 < L) (hd : 0 < d)
    (hgap : criticalBudget L/2*Real.cosh (L/d) < d*Real.sin (t/2)) :
    ∃ δ > 0, ∀ x ∈ Ioc 0 L, step L d t x ≤ x-δ := by
  let C := criticalBudget L
  let F : ℝ → ℝ := fun δ => (C/2+δ*Real.sinh L)*Real.cosh ((L+δ)/d)
  have hc : Continuous F := by dsimp [F]; fun_prop
  have h0 : F 0 < d*Real.sin (t/2) := by simpa [F,C] using hgap
  have he : ∀ᶠ δ in 𝓝 (0:ℝ), F δ < d*Real.sin (t/2) :=
    hc.continuousAt.eventually_lt_const h0
  obtain ⟨η,hη,hh⟩ := Metric.eventually_nhds_iff.mp he
  let δ := η/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hdgap : (C/2+δ*Real.sinh L)*Real.cosh ((L+δ)/d) < d*Real.sin (t/2) := by
    apply hh
    rw [Real.dist_eq,sub_zero,abs_of_pos hδ]
    dsimp [δ]; linarith
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  refine ⟨δ,hδ,?_⟩
  intro x hx
  have hsx := Real.sinh_pos_iff.mpr hx.1
  let y := (L-x+δ)/d
  have hy : 0 ≤ y := div_nonneg (by linarith [hx.2]) hd'.le
  have hy' : y ≤ (L+δ)/d := div_le_div_of_nonneg_right (by linarith [hx.1]) hd'.le
  have hcosh : Real.cosh y ≤ Real.cosh ((L+δ)/d) :=
    Real.cosh_le_cosh.mpr (by simpa [abs_of_nonneg hy, abs_of_nonneg (hy.trans hy')] using hy')
  have hbound : (L-x+δ)*Real.sinh x ≤ C/2+δ*Real.sinh L := by
    have h := variational_le (x:=x) (L:=L) ⟨hx.1.le,hx.2⟩
    dsimp [C]; nlinarith [mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr hx.2) hδ.le]
  have hprod : (d:ℝ)*Real.sinh x*Real.sinh y < d*Real.sin (t/2) := calc
    _ ≤ (d:ℝ)*Real.sinh x*(y*Real.cosh ((L+δ)/d)) :=
      mul_le_mul_of_nonneg_left ((sinh_le_tangent' hy).trans
        (mul_le_mul_of_nonneg_left hcosh hy)) (by positivity)
    _ = ((L-x+δ)*Real.sinh x)*Real.cosh ((L+δ)/d) := by dsimp [y]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (Real.cosh_pos _).le
    _ < _ := hdgap
  have hcmp : Real.sinh y < Real.sin (t/2)/Real.sinh x := by
    apply (lt_div_iff₀ hsx).mpr
    apply (mul_lt_mul_iff_right₀ hd').mp
    linarith only [hprod]
  have ha := Real.arsinh_strictMono hcmp
  rw [Real.arsinh_sinh] at ha
  have h := (div_lt_iff₀ hd').mp ha
  unfold step; linarith

/-- A coarse quadratic upper estimate is enough to get a bounded
additive error on the required degree. -/
theorem cosh_quadratic {z L : ℝ} (hz : 0 ≤ z) (hzL : z ≤ L) :
    Real.cosh z ≤ 1+z^2*Real.cosh L := by
  rcases hz.eq_or_lt with rfl | hz
  · simp
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope Real.cosh Real.sinh hz
    Real.continuous_cosh.continuousOn (fun x _ => Real.hasDerivAt_cosh x)
  simp only [Real.cosh_zero,sub_zero,eq_div_iff hz.ne'] at he
  have hc : Real.cosh u ≤ Real.cosh L := Real.cosh_le_cosh.mpr
    (by simpa [abs_of_pos hu.1,abs_of_nonneg (hz.le.trans hzL)] using hu.2.le.trans hzL)
  have hs : Real.sinh u ≤ z*Real.cosh L :=
    (sinh_le_tangent' hu.1.le).trans
      (mul_le_mul hu.2.le hc (Real.cosh_pos _).le hz.le)
  nlinarith only [he,mul_le_mul_of_nonneg_right hs hz.le]

/-- Explicit sufficient scalar slack at degree d+1, with deliberately
loose constants. It has the right first-order term B/(d+1). -/
theorem gap_of_slack {L B : ℝ} {d : ℕ} (hL : 0<L) (hB : 0<B)
    (hd : 0<d) (ht : B/(2*((d:ℝ)+1)) ≤ 1)
    (hslack : (B-criticalBudget L-B/((d:ℝ)+1))*((d:ℝ)+1)^2 >
       B^3/16+4*criticalBudget L*L^2*Real.cosh L) :
    criticalBudget L/2*Real.cosh (L/d) <
      d*Real.sin ((B/((d:ℝ)+1))/2) := by
  let D : ℝ := (d:ℝ)+1
  let C := criticalBudget L
  let y := B/(2*D)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hD : 0 < D := by dsimp [D]; positivity
  have hy : 0<y := by dsimp [y]; positivity
  have hC : 0 ≤ C := by
    have h := variational_le (L:=L) (x:=0) ⟨le_rfl,hL.le⟩
    simp at h
    dsimp [C]; linarith
  have hs := Real.sin_gt_sub_cube hy ht
  have hdy : (d:ℝ)*(y-y^3/4) < d*Real.sin y :=
    mul_lt_mul_of_pos_left hs hd'
  have hterm : B/2-B/(2*D)-B^3/(32*D^2) ≤ (d:ℝ)*(y-y^3/4) := by
    dsimp [y]
    field_simp [hD.ne']
    have h := show (d:ℝ)+1=D from rfl
    nlinarith only [h, pow_nonneg hB.le 3]
  have hsin := hterm.trans_lt hdy
  have hz : L/(d:ℝ) ≤ L := (div_le_iff₀ hd').mpr (by nlinarith only [mul_nonneg hL.le (sub_nonneg.mpr hd1)])
  have hcosh := cosh_quadratic (show 0≤L/(d:ℝ) by positivity) hz
  have hz' : L/(d:ℝ) ≤ 2*L/D := by
    apply (div_le_div_iff₀ hd' hD).mpr
    dsimp [D]
    nlinarith only [mul_nonneg hL.le (sub_nonneg.mpr hd1)]
  have hsquare : (L/(d:ℝ))^2 ≤ (2*L/D)^2 :=
    pow_le_pow_left₀ (by positivity) hz' 2
  have hcosh' : Real.cosh (L/d) ≤ 1+(2*L/D)^2*Real.cosh L := by
    exact hcosh.trans (by linarith only [mul_le_mul_of_nonneg_right hsquare (Real.cosh_pos L).le])
  have hleft := mul_le_mul_of_nonneg_left hcosh' (show 0≤C/2 by positivity)
  have hstrict : C/2*(1+(2*L/D)^2*Real.cosh L) <
      B/2-B/(2*D)-B^3/(32*D^2) := by
    apply (mul_lt_mul_iff_right₀ (show 0 < 2*D^2 by positivity)).mp
    field_simp [hD.ne']
    change B^3/16+4*C*L^2*Real.cosh L < (B-C-B/D)*D^2 at hslack
    have haux : (B-C-B/D)*D^2=(B-C)*D^2-B*D := by field_simp [hD.ne'] <;> ring
    rw [haux] at hslack
    nlinarith only [hslack]
  have h := hleft.trans_lt (hstrict.trans hsin)
  have hey : y=(B/((d:ℝ)+1))/2 := by
    change B/(2*D) = (B/D)/2
    field_simp [hD.ne'] <;> ring
  simpa [hey,C] using h

#print axioms decrement_of_gap
#print axioms cosh_quadratic
#print axioms gap_of_slack

end
end RelationalCompatibility.Branching
