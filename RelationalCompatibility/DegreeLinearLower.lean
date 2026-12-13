import RelationalCompatibility.ResidualCertificate

/-! R57: turn the exact residual certificate into a bounded-additive-error
lower estimate. The explicit smallness hypothesis is implied by sufficiently
small positive excess at fixed L; no tree or uniform-edge assumption. -/
namespace RelationalCompatibility.ResidualDegree
open Classical PhaseGraph DegreeObstruction
noncomputable section

theorem scalar_linear_lower {B K ε d : ℝ}
    (hB : 0 < B) (hK : 0 ≤ K) (hε : 0 < ε) (hd : 0 < d)
    (hlarge : 3*K*B ≤ d)
    (h : B/(1+K*B/d)^2 < ε*d) :
    B/ε - 4*K*B < d := by
  let y := K*B/d
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hy' : y ≤ 1/3 := by
    dsimp [y]
    apply (div_le_iff₀ hd).mpr
    linarith only [hlarge]
  have hu : 0 < 1+y := by linarith
  have hu2 : 0 < (1+y)^2 := by positivity
  have hsq : (1+y)^2 ≤ 2 := by
    nlinarith only [hy,hy',mul_nonneg (sub_nonneg.mpr hy') (show 0 ≤ y+1/3 by linarith)]
  change B/(1+y)^2 < ε*d at h
  have hhalf : B/2 ≤ B/(1+y)^2 :=
    div_le_div_of_nonneg_left hB.le hu2 hsq
  have hBd : B < 2*ε*d := by linarith only [hhalf.trans_lt h]
  have hyε : y ≤ 2*K*ε := by
    dsimp [y]
    apply (div_le_iff₀ hd).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hBd.le hK]
  have hrec : 1-2*y ≤ 1/(1+y)^2 := by
    apply (le_div_iff₀ hu2).mpr
    nlinarith only [mul_nonneg (sq_nonneg y) (show 0 ≤ 3+2*y by linarith)]
  have hbase : B*(1-2*y) ≤ B/(1+y)^2 := by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left hrec hB.le
  have hfinal : B-4*K*B*ε < ε*d := by
    nlinarith only [hbase.trans_lt h, mul_le_mul_of_nonneg_left hyε hB.le]
  have hh : B/ε < d+4*K*B := (div_lt_iff₀ hε).mpr (by nlinarith only [hfinal])
  linarith only [hh]

variable {V : Type*} [DecidableEq V] (G : PhaseGraph V)

theorem linear_degree_lower {s : Finset V} {L x ε : ℝ} {d : ℕ}
    (hL : 0 < L) (hx : x+Real.tanh x=L) (hε : 0 < ε) (hd : 0 < d)
    (deg : DegreeLE G s d)
    (hb : G.WithinBudget s (criticalBudget L+ε))
    (hsmall : 3*ε*(3*kappa x*(criticalBudget L+ε))^2 ≤
      Real.sinh x*(L-x)^3)
    (z : V → ℂ) (hz : ∀ u ∈ s, ‖z u‖=Real.exp (-L))
    (hzero : G.partition s z=0) :
    (criticalBudget L+ε)/ε - 4*kappa x*(criticalBudget L+ε) < (d:ℝ) := by
  obtain ⟨y,hy,_,hC,huniq⟩ := criticalBudget_attained hL
  obtain rfl := huniq x hx
  let B := criticalBudget L+ε
  let K := kappa x
  have hc := Real.sinh_pos_iff.mpr hy.1
  have ha := sub_pos.mpr hy.2
  have hCpos : 0 < criticalBudget L := by rw [hC]; positivity
  have hB : 0 < B := by dsimp [B]; linarith
  have hK : 0 ≤ K := by dsimp [K,kappa]; positivity
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hg := degree_gap G hL hx hd deg hb z hz hzero
  have hg' := (div_lt_iff₀ (by positivity : 0 < 3*(d:ℝ)^2)).mp hg
  have hsq : (3*K*B)^2 < (d:ℝ)^2 := by
    apply (mul_lt_mul_iff_left₀ (show 0 < 3*ε by positivity)).mp
    change 3*ε*(3*K*B)^2 ≤ Real.sinh x*(L-x)^3 at hsmall
    nlinarith only [hsmall,hg']
  have hlarge : 3*K*B ≤ (d:ℝ) := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0 < 3*K*B+d by positivity)
    nlinarith only [hsq,hh]
  have hh := necessary_degree G hL hx hB.le hd deg hb z hz hzero
  have hεB : B-criticalBudget L=ε := by dsimp [B]; ring
  change B/(1+K*B/d)^2 < (B-criticalBudget L)*d at hh
  rw [hεB] at hh
  exact scalar_linear_lower hB hK hε hd' hlarge hh

#print axioms scalar_linear_lower
#print axioms linear_degree_lower
end
end RelationalCompatibility.ResidualDegree
