import RelationalCompatibility.ResidualDegree

/-! R57: explicit necessary degree inequality derived from the residual
invariant. This isolates the quantitative scalar algebra from graph
induction and does not claim the asymptotic upper bound. -/
namespace RelationalCompatibility.ResidualDegree
open Classical PhaseGraph DegreeObstruction
noncomputable section

def kappa (x : ℝ) : ℝ := Real.cosh x/(2*Real.sinh x^2)

def scale (x B : ℝ) (d : ℕ) : ℝ := 1+kappa x*B/d

def alpha (x B : ℝ) (d : ℕ) : ℝ := 1/(2*Real.sinh x*(scale x B d)^2)

private theorem critical_data {L x : ℝ} (hL : 0 < L)
    (hx : x+Real.tanh x=L) :
    x ∈ Set.Ioo 0 L ∧ criticalBudget L=2*(L-x)*Real.sinh x ∧
      (L-x)*Real.cosh x=Real.sinh x := by
  obtain ⟨y,hy,_,he,hu⟩ := criticalBudget_attained hL
  obtain rfl := hu x hx
  refine ⟨hy,he,?_⟩
  have hc := (Real.cosh_pos x).ne'
  have h : L-x=Real.sinh x/Real.cosh x := by
    rw [← Real.tanh_eq_sinh_div_cosh]
    linarith
  rw [h, div_mul_cancel₀ _ hc]

theorem explicit_parameters {L x B : ℝ} {d : ℕ} (hL : 0 < L)
    (hx : x+Real.tanh x=L) (hB : 0 ≤ B) (hd : 0 < d) :
    0 < alpha x B d ∧
      2*alpha x B d*(Real.sinh x+alpha x B d*Real.cosh x*(B/d))^2 ≤ Real.sinh x ∧
      2*(L-x)*(Real.sinh x+alpha x B d*Real.cosh x*(B/d)) =
        criticalBudget L+B/(d*(scale x B d)^2) := by
  obtain ⟨hxI,hC,ha⟩ := critical_data hL hx
  let c := Real.sinh x
  let h := Real.cosh x
  let u := scale x B d
  let a := alpha x B d
  have hc : 0 < c := Real.sinh_pos_iff.mpr hxI.1
  have hh : 0 < h := Real.cosh_pos x
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hu₁ : 1 ≤ u := by
    unfold u scale kappa
    have hc' : 0 < Real.sinh x := hc
    have := Real.cosh_pos x
    have hn : 0 ≤ Real.cosh x/(2*Real.sinh x^2)*B/d := by positivity
    linarith only [hn]
  have hu : 0 < u := lt_of_lt_of_le zero_lt_one hu₁
  have ha' : a=1/(2*c*u^2) := rfl
  have ha₀ : 0 < a := by rw [ha']; positivity
  have ha₁ : a ≤ 1/(2*c) := by
    rw [ha']
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have hsq : 1 ≤ u^2 := by nlinarith only [hu₁, sq_nonneg (u-1)]
    nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2*c by positivity)]
  let X := c+a*h*(B/d)
  have hX : 0 < X := by dsimp [X]; positivity
  have he : c*u=c+(1/(2*c))*h*(B/d) := by
    change c*(1+h/(2*c^2)*B/d)=_
    field_simp [hc.ne',hd'.ne'] <;> ring
  have hXU : X ≤ c*u := by
    rw [he]
    dsimp [X]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha₁ hh.le) (div_nonneg hB hd'.le)
    linarith only [hmul]
  have hs : 2*a*X^2 ≤ c := calc
    _ ≤ 2*a*(c*u)^2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX.le hXU 2) (by positivity)
    _ = c := by rw [ha']; field_simp [hc.ne',hu.ne'] <;> ring
  have hcap : 2*(L-x)*X=criticalBudget L+B/(d*u^2) := by
    change (L-x)*h=c at ha
    rw [hC]
    change 2*(L-x)*(c+a*h*(B/d))=2*(L-x)*c+B/(d*u^2)
    calc
      _ = 2*(L-x)*c + 2*a*((L-x)*h)*(B/d) := by ring
      _ = _ := by
        rw [ha,ha']
        field_simp [hc.ne',hu.ne',hd'.ne'] <;> ring
  exact ⟨ha₀,hs,hcap⟩

variable {V : Type*} [DecidableEq V] (G : PhaseGraph V)

theorem explicit_nonvanishing {s : Finset V} {L x B : ℝ} {d : ℕ}
    (hL : 0 < L) (hx : x+Real.tanh x=L) (hB : 0 ≤ B) (hd : 0 < d)
    (deg : DegreeLE G s d) (hb : G.WithinBudget s B)
    (hcap : B ≤ criticalBudget L+B/(d*(scale x B d)^2))
    (z : V → ℂ) (hz : ∀ u ∈ s, ‖z u‖=Real.exp (-L)) :
    G.partition s z ≠ 0 := by
  obtain ⟨ha,hs,he⟩ := explicit_parameters hL hx hB hd
  exact residual_nonvanishing G (critical_data hL hx).1.1 ha.le hd hs
    (he.symm ▸ hcap) deg hb z hz

/-- Every cancelling graph at a positive integer degree cap has this
strict budget-degree inequality. The cap can in particular be its
actual maximum degree. -/
theorem necessary_degree {s : Finset V} {L x B : ℝ} {d : ℕ}
    (hL : 0 < L) (hx : x+Real.tanh x=L) (hB : 0 ≤ B) (hd : 0 < d)
    (deg : DegreeLE G s d) (hb : G.WithinBudget s B)
    (z : V → ℂ) (hz : ∀ u ∈ s, ‖z u‖=Real.exp (-L))
    (hzero : G.partition s z=0) :
    B/(scale x B d)^2 < (B-criticalBudget L)*d := by
  have h : criticalBudget L+B/(d*(scale x B d)^2) < B := by
    by_contra! h
    exact explicit_nonvanishing G hL hx hB hd deg hb h z hz hzero
  have hc := Real.sinh_pos_iff.mpr (critical_data hL hx).1.1
  have hh := Real.cosh_pos x
  have hu : 0 < scale x B d := by unfold scale kappa; positivity
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have ht : B/(d*(scale x B d)^2) < B-criticalBudget L := by linarith
  have hmul := (div_lt_iff₀ (by positivity : 0 < (d:ℝ)*(scale x B d)^2)).mp ht
  apply (div_lt_iff₀ (by positivity : 0 < (scale x B d)^2)).mpr
  nlinarith only [hmul]

#print axioms explicit_parameters
#print axioms explicit_nonvanishing
#print axioms necessary_degree

end
end RelationalCompatibility.ResidualDegree
