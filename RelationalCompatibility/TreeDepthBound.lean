import RelationalCompatibility.SharpDegree

/-! Explicit depth and order certificate for the constructive R49 tree.
The decrement here is slightly more conservative than the analytical
sqrt(sinh² L+1) denominator, to keep the proof elementary. -/
namespace RelationalCompatibility.Branching
open Set
noncomputable section

def gap (L : ℝ) (d : ℕ) (t : ℝ) : ℝ :=
  d*Real.sin (t/2)-criticalBudget L/2*Real.cosh (L/d)

def explicitDecrement (L : ℝ) (d : ℕ) (t : ℝ) : ℝ :=
  gap L d t/(Real.sinh L+1)

theorem explicit_decrement_pos {L t : ℝ} {d : ℕ} (hL : 0<L)
    (hg : 0<gap L d t) : 0<explicitDecrement L d t :=
  div_pos hg (by linarith [Real.sinh_pos_iff.mpr hL])

private theorem sinh_le_tangent'' {y : ℝ} (hy : 0≤y) :
    Real.sinh y ≤ y*Real.cosh y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hy
    Real.continuous_sinh.continuousOn (fun u _ => Real.hasDerivAt_sinh u)
  simp only [Real.sinh_zero,sub_zero,eq_div_iff hy.ne'] at he
  have hle := Real.cosh_le_cosh.mpr (show |c|≤|y| by
    simpa [abs_of_pos hc.1,abs_of_pos hy] using hc.2.le)
  nlinarith only [he,mul_nonneg hy.le (sub_nonneg.mpr hle)]

theorem explicit_step {L t : ℝ} {d : ℕ} (hL : 0<L) (hd : 0<d)
    (hg : 0<gap L d t) (x : ℝ) (hx : x∈Ioc 0 L) :
    step L d t x ≤ x-explicitDecrement L d t := by
  let c := Real.sinh x
  let s := Real.sin (t/2)
  let y := (L-x)/(d:ℝ)
  let w := Real.arsinh (s/c)
  have hc : 0<c := Real.sinh_pos_iff.mpr hx.1
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hy : 0≤y := div_nonneg (sub_nonneg.mpr hx.2) hd'.le
  have hyL : y≤L/d := div_le_div_of_nonneg_right (by linarith [hx.1]) hd'.le
  have hcosh := Real.cosh_le_cosh.mpr (show |y|≤|L/d| by
    simpa [abs_of_nonneg hy,abs_of_nonneg (hy.trans hyL)] using hyL)
  have hvar : (L-x)*c≤criticalBudget L/2 := variational_le ⟨hx.1.le,hx.2⟩
  have hb : (d:ℝ)*c*Real.sinh y ≤ criticalBudget L/2*Real.cosh (L/d) := calc
    _ ≤ (d:ℝ)*c*(y*Real.cosh (L/d)) :=
      mul_le_mul_of_nonneg_left ((sinh_le_tangent'' hy).trans
        (mul_le_mul_of_nonneg_left hcosh hy)) (by positivity)
    _ = (L-x)*c*Real.cosh (L/d) := by dsimp [y]; field_simp [hd'.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hvar (Real.cosh_pos _).le
  have hgap : gap L d t ≤ (d:ℝ)*(s-c*Real.sinh y) := by
    unfold gap
    change (d:ℝ)*s-criticalBudget L/2*Real.cosh (L/d) ≤ _
    linarith only [hb]
  have hstrict : c*Real.sinh y < s := by
    apply (mul_lt_mul_iff_left₀ hd').mp
    nlinarith only [hg,hgap]
  have hyw : y<w := by
    have hdiv : Real.sinh y < s/c := (lt_div_iff₀ hc).mpr (by rwa [mul_comm (Real.sinh y) c])
    have hh := Real.arsinh_strictMono hdiv
    rw [Real.arsinh_sinh] at hh
    exact hh
  have hw : 0<w := hy.trans_lt hyw
  have hsw : Real.sinh w=s/c := Real.sinh_arsinh _
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hyw
    Real.continuous_sinh.continuousOn (fun u _ => Real.hasDerivAt_sinh u)
  rw [eq_div_iff (sub_ne_zero.mpr hyw.ne')] at he
  have huw : Real.cosh u≤Real.cosh w := Real.cosh_le_cosh.mpr
    (by simpa [abs_of_pos (hy.trans_lt hu.1),abs_of_pos hw] using hu.2.le)
  have hexp : Real.exp (-w)≤1 := (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)).le
  have hcs : Real.cosh w≤Real.sinh w+1 := by
    have h := Real.cosh_sub_sinh w
    linarith only [h,hexp]
  have hcuw : c*Real.cosh u≤Real.sinh L+1 := calc
    _ ≤ c*Real.cosh w := mul_le_mul_of_nonneg_left huw hc.le
    _ ≤ c*(Real.sinh w+1) := mul_le_mul_of_nonneg_left hcs hc.le
    _ = s+c := by rw [hsw]; field_simp [hc.ne'] <;> ring 
    _ ≤ _ := by
      have hh := Real.sinh_le_sinh.mpr hx.2
      have hs := Real.sin_le_one (t/2)
      change c≤Real.sinh L at hh
      change s≤1 at hs
      linarith only [hh,hs]
  have hdiff : s-c*Real.sinh y = c*Real.cosh u*(w-y) := by
    have h := congrArg (fun z : ℝ => c*z) he
    have hh : c*Real.sinh w=s := by rw [hsw]; field_simp [hc.ne']
    nlinarith only [h,hh]
  have hη : gap L d t ≤ (d:ℝ)*(w-y)*(Real.sinh L+1) := calc
    _ ≤ (d:ℝ)*(s-c*Real.sinh y) := hgap
    _ = (d:ℝ)*(w-y)*(c*Real.cosh u) := by rw [hdiff]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcuw (mul_nonneg hd'.le (sub_nonneg.mpr hyw.le))
  have hδ : explicitDecrement L d t≤(d:ℝ)*(w-y) :=
    (div_le_iff₀ (by linarith [Real.sinh_pos_iff.mpr hL] : 0<Real.sinh L+1)).mpr hη
  have hdy : (d:ℝ)*y=L-x := by dsimp [y]; field_simp [hd'.ne'] <;> ring
  change L-(d:ℝ)*w≤x-explicitDecrement L d t
  nlinarith only [hδ,hdy]

theorem positive_prefix_bound {L t δ : ℝ} {d h : ℕ}
    (hL : 0<L) (hδ : 0<δ)
    (hstep : ∀ x∈Ioc 0 L, step L d t x≤x-δ)
    (hpos : ∀ j≤h, 0<orbit L d t j) :
    (h:ℝ)*δ<L := by
  have hb (j : ℕ) (hj : j≤h) : orbit L d t j≤L-(j:ℝ)*δ := by
    induction j with
    | zero => simp [orbit]
    | succ j ih =>
      have hj' : j≤h := by omega
      have hp := hpos j hj'
      have hi := ih hj'
      have hh := hstep _ ⟨hp,hi.trans (by nlinarith only [mul_nonneg (Nat.cast_nonneg j) hδ.le])⟩
      simp only [orbit,if_pos hp,Nat.cast_succ]
      linarith only [hh,hi]
  linarith only [hb h le_rfl,hpos h le_rfl]

theorem depth_le_ceil {L t δ : ℝ} {d h : ℕ}
    (hL : 0<L) (hδ : 0<δ)
    (hstep : ∀ x∈Ioc 0 L, step L d t x≤x-δ)
    (hpos : ∀ j≤h, 0<orbit L d t j) :
    h+1≤⌈L/δ⌉₊ := by
  have hh := positive_prefix_bound hL hδ hstep hpos
  have hh' : (h:ℝ)<L/δ := (lt_div_iff₀ hδ).mpr hh
  have hc := Nat.le_ceil (L/δ)
  have hn : h<⌈L/δ⌉₊ := by exact_mod_cast hh'.trans_le hc
  omega

#print axioms explicit_step
#print axioms depth_le_ceil
end
end RelationalCompatibility.Branching

namespace RelationalCompatibility.TreeWitness
open Classical PhaseGraph DegreeObstruction
noncomputable section

/-- A finite cancelling witness with explicitly bounded depth and order,
for any positive branching gap. -/
theorem explicit_tree {L t : ℝ} {d : ℕ} (hL : 0<L) (hd : 0<d)
    (ht : t∈Set.Icc 0 Real.pi) (hg : 0<Branching.gap L d t) :
    ∃ (n : ℕ) (T : Rooted), n≤⌈L/Branching.explicitDecrement L d t⌉₊ ∧
      Built d n T ∧ Fintype.card T.V=order d n ∧
      DegreeLE T.net Finset.univ (d+1) ∧
      (∀ v, ‖T.activity v‖=Real.exp (-L)) ∧
      T.net.WithinBudget Finset.univ (((d:ℝ)+1)*t) ∧
      T.net.partition Finset.univ T.activity=0 := by
  have hδ := Branching.explicit_decrement_pos hL hg
  have hstep : ∀ x∈Set.Ioc 0 L, Branching.step L d t x≤
      x-Branching.explicitDecrement L d t := Branching.explicit_step hL hd hg
  obtain ⟨h,hpos,hcross⟩ := Branching.first_crossing hL hδ hstep
  obtain ⟨θ,hθ,hval⟩ := Branching.tune hL (hpos h le_rfl) ht.1 hcross
  have child := realize_orbit (L:=L) (d:=d) ht h (fun j hj => hpos j hj.le)
  obtain ⟨T,hbuilt,hc,hD,hU⟩ := realize_layer (hpos h le_rfl) hθ ht.2 child (-1)
    (by rw [hval]; simp)
  refine ⟨h+1,T,Branching.depth_le_ceil hL hδ hstep hpos,hbuilt,
    (built_size_degree hbuilt).1,built_degreeLE hbuilt,hc.magnitude,
    fun v _ => hc.incident v,?_⟩
  rw [partition_eq,hU]; ring

#print axioms explicit_tree
end
end RelationalCompatibility.TreeWitness
