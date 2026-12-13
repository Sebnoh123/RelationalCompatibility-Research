import RelationalCompatibility.CriticalBudget
import RelationalCompatibility.Mobius
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic

/-! Finite selection and crossing for the constructive half of R49. Work in
x = -log r, stopping before evaluating another Möbius factor at r ≥ 1. -/
namespace RelationalCompatibility
namespace Branching
open Filter Set
open scoped Topology
noncomputable section

theorem variational_le {L x : ℝ} (hx : x ∈ Icc 0 L) :
    (L-x)*Real.sinh x ≤ criticalBudget L / 2 := by
  let f : ℝ → ℝ := fun y => (L-y)*Real.sinh y
  have hc : Continuous f := (continuous_const.sub continuous_id).mul Real.continuous_sinh
  have h := le_csSup (isCompact_Icc.image hc).bddAbove (show f x ∈ f '' Icc 0 L from ⟨x,hx,rfl⟩)
  unfold criticalBudget
  change f x ≤ 2 * sSup (f '' Icc 0 L) / 2
  linarith

theorem critical_value_of_root {L x : ℝ} (hL : 0 < L) (hx : x + Real.tanh x = L) :
    criticalBudget L = 2 * Real.sinh x ^ 2 / Real.cosh x := by
  obtain ⟨y, _, _, hC, unique⟩ := criticalBudget_attained hL
  obtain rfl := unique x hx
  rw [hC, show L - x = Real.tanh x by linarith, Real.tanh_eq_sinh_div_cosh]
  ring

private theorem sinh_le_tangent {y : ℝ} (hy : 0 ≤ y) : Real.sinh y ≤ y * Real.cosh y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hy
    Real.continuous_sinh.continuousOn (fun u _ => Real.hasDerivAt_sinh u)
  simp only [Real.sinh_zero, sub_zero, eq_div_iff hy.ne'] at he
  have hle := Real.cosh_le_cosh.mpr (show |c| ≤ |y| by
    simpa [abs_of_pos hc.1, abs_of_pos hy] using hc.2.le)
  nlinarith only [he, mul_nonneg hy.le (sub_nonneg.mpr hle)]

/-- x-coordinate after one d-child layer. Only used at x > 0. -/
def step (L : ℝ) (d : ℕ) (t x : ℝ) : ℝ :=
  L - d * Real.arsinh (Real.sin (t/2) / Real.sinh x)

/-- Select a finite d with a *uniform* positive decrement. Spend part of the
strict budget excess on δ before taking the large-d limit. -/
theorem select_degree {L B : ℝ} (hL : 0 < L) (hB : criticalBudget L < B) :
    ∃ (d : ℕ) (t δ : ℝ), 0 < d ∧ 0 < t ∧ t ≤ Real.pi ∧
      ((d : ℝ) + 1) * t = B ∧
      criticalBudget L / 2 * Real.cosh (L / d) < d * Real.sin (t / 2) ∧
      0 < δ ∧ ∀ x ∈ Ioc 0 L, step L d t x ≤ x - δ := by
  let C := criticalBudget L
  have hC : 0 ≤ C := by
    have h := variational_le (x := 0) (L := L) ⟨le_rfl, hL.le⟩
    simp only [Real.sinh_zero, mul_zero] at h
    dsimp [C]; linarith
  have hB' : C < B := hB
  have hB₀ : 0 < B := hC.trans_lt hB'
  let δ := (B-C)/(4*Real.sinh L)
  have hsL := Real.sinh_pos_iff.mpr hL
  have hδ : 0 < δ := div_pos (sub_pos.mpr hB') (by positivity)
  have hslack : C/2+δ*Real.sinh L < B/2 := by
    dsimp [δ]; field_simp [hsL.ne']; nlinarith [mul_pos (sub_pos.mpr hB') hsL]
  let t (n : ℕ) : ℝ := B/(n+1)
  have htend : Tendsto t atTop (𝓝 0) := by
    simpa [t, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul B
  have hhalf := htend.div_const 2
  have hsinc : Tendsto (fun n => Real.sinc (t n/2)) atTop (𝓝 1) := by
    simpa using Real.continuous_sinc.continuousAt.tendsto.comp (by simpa using hhalf :
      Tendsto (fun n => t n/2) atTop (𝓝 0))
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)*Real.sin (t n/2)) atTop (𝓝 (B/2)) := by
    have h := ((tendsto_natCast_div_add_atTop (1:ℝ)).mul_const (B/2)).mul hsinc
    simp only [one_mul, mul_one] at h
    apply h.congr
    intro n
    have htn : 0 < t n/2 := by dsimp [t]; positivity
    dsimp only [t] at htn ⊢
    rw [Real.sinc_of_ne_zero htn.ne']
    field_simp
  have hleft : Tendsto (fun n : ℕ => (C/2+δ*Real.sinh L)*Real.cosh ((L+δ)/n))
      atTop (𝓝 (C/2+δ*Real.sinh L)) := by
    simpa using (Real.continuous_cosh.continuousAt.tendsto.comp
      (tendsto_const_div_atTop_nhds_zero_nat (L+δ))).const_mul (C/2+δ*Real.sinh L)
  obtain ⟨d,hd,htπ,hdgap⟩ := ((eventually_gt_atTop 0).and
    ((htend.eventually_lt_const Real.pi_pos).and (hleft.eventually_lt hlim hslack))).exists
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hη : C / 2 * Real.cosh (L / d) < d * Real.sin (t d / 2) := by
    apply lt_of_le_of_lt _ hdgap
    apply mul_le_mul <;> try positivity
    · linarith [mul_pos hδ hsL]
    · apply Real.cosh_le_cosh.mpr
      rw [abs_of_nonneg (by positivity : 0 ≤ L / d),
        abs_of_nonneg (by positivity : 0 ≤ (L + δ) / d)]
      exact div_le_div_of_nonneg_right (by linarith) hd'.le
  refine ⟨d,t d,δ,hd,div_pos hB₀ (by positivity),htπ.le,?_,hη,hδ,?_⟩
  · dsimp [t]; field_simp
  · intro x hx
    have hsx := Real.sinh_pos_iff.mpr hx.1
    let y := (L-x+δ)/d
    have hy : 0 ≤ y := div_nonneg (by linarith [hx.2]) hd'.le
    have hy' : y ≤ (L+δ)/d := div_le_div_of_nonneg_right (by linarith [hx.1]) hd'.le
    have hcosh : Real.cosh y ≤ Real.cosh ((L+δ)/d) :=
      Real.cosh_le_cosh.mpr (by simpa [abs_of_nonneg hy, abs_of_nonneg (hy.trans hy')] using hy')
    have hbound : (L-x+δ)*Real.sinh x ≤ C/2+δ*Real.sinh L := by
      have h := variational_le (x:=x) (L:=L) ⟨hx.1.le,hx.2⟩
      dsimp [C]; nlinarith [mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr hx.2) hδ.le]
    have he : (d:ℝ)*Real.sinh x*Real.sinh y < d*Real.sin (t d/2) := calc
      _ ≤ (d:ℝ)*Real.sinh x*(y*Real.cosh ((L+δ)/d)) :=
        mul_le_mul_of_nonneg_left ((sinh_le_tangent hy).trans
          (mul_le_mul_of_nonneg_left hcosh hy)) (by positivity)
      _ = ((L-x+δ)*Real.sinh x)*Real.cosh ((L+δ)/d) := by dsimp [y]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hbound (Real.cosh_pos _).le
      _ < _ := hdgap
    have hcmp : Real.sinh y < Real.sin (t d/2)/Real.sinh x := by
      apply (lt_div_iff₀ hsx).mpr
      apply (mul_lt_mul_iff_right₀ hd').mp
      linarith only [he]
    have ha := Real.arsinh_strictMono hcmp
    rw [Real.arsinh_sinh] at ha
    have h := (div_lt_iff₀ hd').mp ha
    unfold step; linarith

def orbit (L : ℝ) (d : ℕ) (t : ℝ) : ℕ → ℝ
  | 0 => L
  | n+1 => if 0 < orbit L d t n then step L d t (orbit L d t n) else orbit L d t n

theorem first_crossing {L δ t : ℝ} {d : ℕ} (hL : 0 < L) (hδ : 0 < δ)
    (hstep : ∀ x ∈ Ioc 0 L, step L d t x ≤ x-δ) :
    ∃ h : ℕ, (∀ j ≤ h, 0 < orbit L d t j) ∧ step L d t (orbit L d t h) ≤ 0 := by
  classical
  let a := orbit L d t
  have hex : ∃ n, a n ≤ 0 := by
    by_contra! h
    have hb (n : ℕ) : a n ≤ L-(n:ℝ)*δ := by
      induction n with
      | zero => simp [a, orbit]
      | succ n ih =>
        have hn := hstep (a n) ⟨h n, ih.trans (by nlinarith [mul_nonneg (Nat.cast_nonneg n) hδ.le])⟩
        change (if 0 < a n then _ else _) ≤ _
        rw [if_pos (h n), Nat.cast_succ]; linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (L/δ)
    have := (div_lt_iff₀ hδ).mp hn
    linarith [hb n, h n]
  have hmin := Nat.find_spec hex
  have hfirst (j) (hj : j < Nat.find hex) : 0 < a j := lt_of_not_ge (Nat.find_min hex hj)
  cases he : Nat.find hex with
  | zero => rw [he] at hmin; exact (hL.not_ge hmin).elim
  | succ h =>
    have hpos (j) (hj : j ≤ h) := hfirst j (he ▸ Nat.lt_succ_of_le hj)
    refine ⟨h, hpos, ?_⟩
    rw [he] at hmin
    simpa only [a, orbit, if_pos (hpos h le_rfl)] using hmin

/-- Amplification in logarithmic radius coordinates, for angles in [0,π]. -/
def amp (x t : ℝ) : ℝ := Real.exp (Real.arsinh (Real.sin (t/2) / Real.sinh x))

theorem exp_neg_step (L : ℝ) (d : ℕ) (t x : ℝ) :
    Real.exp (-step L d t x) = Real.exp (-L) * amp x t ^ d := by
  rw [step, neg_sub, sub_eq_neg_add, Real.exp_add, Real.exp_nat_mul, amp]

/-- Obtain an actual complex child target for the chosen angle, rather than
assuming the same phase maximizes the gain for different angles. -/
theorem attained {x t : ℝ} (hx : 0 < x) (ht : t ∈ Icc 0 Real.pi) :
    ∃ m : ℂ, ‖m‖ = Real.exp (-x) ∧
      ‖(1+Complex.exp (Complex.I*t)*m)/(1+m)‖ = amp x t := by
  obtain ⟨m, hm, he⟩ := mobius_disk_attained (Complex.norm_exp_I_mul_ofReal t)
    (Real.exp_pos (-x)).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  refine ⟨m, hm, ?_⟩
  have hd : 1 - Real.exp (-x) ^ 2 = 2 * Real.exp (-x) * Real.sinh x := by
    rw [Real.sinh_eq, Real.exp_neg]; field_simp
  have hs : 0 ≤ Real.sin (t/2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [ht.1]) (by linarith [ht.1, ht.2])
  rw [he, amp, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hs, abs_of_pos (by norm_num : (0:ℝ)<2), hd]
  congr 2
  field_simp [(Real.sinh_pos_iff.mpr hx).ne']

theorem tune {L x t : ℝ} {d : ℕ} (hL : 0 < L) (hx : 0 < x) (ht : 0 ≤ t)
    (cross : step L d t x ≤ 0) :
    ∃ t₀ ∈ Icc 0 t, Real.exp (-L) * amp x t₀ ^ d = 1 := by
  let f (u : ℝ) := Real.exp (-L)*amp x u ^ d
  have harg : Continuous (fun u : ℝ => Real.sin (u/2) / Real.sinh x) :=
    (Real.continuous_sin.comp (continuous_id.div_const 2)).div continuous_const
      (fun _ => (Real.sinh_pos_iff.mpr hx).ne')
  have hf : Continuous f :=
    continuous_const.mul ((Real.continuous_exp.comp (Real.continuous_arsinh.comp harg)).pow d)
  apply intermediate_value_Icc ht hf.continuousOn
  constructor
  · simpa [f, amp] using (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL.le))
  · change 1 ≤ Real.exp (-L)*amp x t ^ d
    rw [← exp_neg_step]; exact Real.one_le_exp_iff.mpr (neg_nonneg.mpr cross)

#print axioms variational_le
#print axioms critical_value_of_root
#print axioms select_degree
#print axioms first_crossing
#print axioms exp_neg_step
#print axioms attained
#print axioms tune

end
end Branching
end RelationalCompatibility
