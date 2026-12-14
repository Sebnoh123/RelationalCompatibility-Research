import RelationalCompatibility.TreeDepthBound

/-! Constructive finite-degree sufficiency and explicit depth bound. -/
namespace RelationalCompatibility.Branching
open Set
noncomputable section

/-- Uniform decrement from the exact pointwise variational bound, not the older
cosh relaxation. M need not yet be formalized as a maximum. -/
theorem exact_gap_step {L t M : ℝ} {d : ℕ} (hL : 0<L) (hd : 0<d)
    (hg : M < Real.sin (t/2))
    (hM : ∀ x ∈ Icc 0 L, Real.sinh x * Real.sinh ((L-x)/(d:ℝ)) ≤ M)
    (x : ℝ) (hx : x∈Ioc 0 L) :
    step L d t x ≤ x-((d:ℝ)*(Real.sin (t/2)-M)/(Real.sinh L+1)) := by
  let c := Real.sinh x
  let s := Real.sin (t/2)
  let y := (L-x)/(d:ℝ)
  let w := Real.arsinh (s/c)
  have hc : 0<c := Real.sinh_pos_iff.mpr hx.1
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hy : 0≤y := div_nonneg (sub_nonneg.mpr hx.2) hd'.le
  have hb : c*Real.sinh y ≤ M := hM x ⟨hx.1.le,hx.2⟩
  have hgap : (d:ℝ)*(s-M) ≤ (d:ℝ)*(s-c*Real.sinh y) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) hd'.le
  have hstrict : c*Real.sinh y < s := hb.trans_lt hg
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
  have hη : (d:ℝ)*(s-M) ≤ (d:ℝ)*(w-y)*(Real.sinh L+1) := calc
    _ ≤ (d:ℝ)*(s-c*Real.sinh y) := hgap
    _ = (d:ℝ)*(w-y)*(c*Real.cosh u) := by rw [hdiff]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcuw (mul_nonneg hd'.le (sub_nonneg.mpr hyw.le))
  have hδ : (d:ℝ)*(s-M)/(Real.sinh L+1)≤(d:ℝ)*(w-y) :=
    (div_le_iff₀ (by linarith [Real.sinh_pos_iff.mpr hL] : 0<Real.sinh L+1)).mpr hη
  have hdy : (d:ℝ)*y=L-x := by dsimp [y]; field_simp [hd'.ne'] <;> ring
  change L-(d:ℝ)*w≤x-((d:ℝ)*(s-M)/(Real.sinh L+1))
  nlinarith only [hδ,hdy]


#print axioms exact_gap_step
end
end RelationalCompatibility.Branching

namespace RelationalCompatibility.TreeWitness
open Classical PhaseGraph DegreeObstruction
noncomputable section

/-- Strict exact variational gap suffices at the specified branching degree.
The upper bound M is explicit; no existence of a maximum is assumed. -/
theorem exact_gap_tree {L t M : ℝ} {d : ℕ} (hL : 0<L) (hd : 0<d)
    (ht : t∈Set.Icc 0 Real.pi) (hg : M < Real.sin (t/2))
    (hM : ∀ x ∈ Set.Icc 0 L, Real.sinh x * Real.sinh ((L-x)/(d:ℝ)) ≤ M) :
    ∃ (n : ℕ) (T : Rooted), n≤⌈L/((d:ℝ)*(Real.sin (t/2)-M)/(Real.sinh L+1))⌉₊ ∧
      Built d n T ∧ Fintype.card T.V=order d n ∧
      DegreeLE T.net Finset.univ (d+1) ∧
      (∀ v, ‖T.activity v‖=Real.exp (-L)) ∧
      T.net.WithinBudget Finset.univ (((d:ℝ)+1)*t) ∧
      T.net.partition Finset.univ T.activity=0 := by
  let δ := (d:ℝ)*(Real.sin (t/2)-M)/(Real.sinh L+1)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hδ : 0<δ := div_pos (mul_pos hd' (sub_pos.mpr hg))
    (by linarith [Real.sinh_pos_iff.mpr hL])
  have hstep : ∀ x∈Set.Ioc 0 L, Branching.step L d t x≤x-δ :=
    Branching.exact_gap_step hL hd hg hM
  obtain ⟨h,hpos,hcross⟩ := Branching.first_crossing hL hδ hstep
  obtain ⟨θ,hθ,hval⟩ := Branching.tune hL (hpos h le_rfl) ht.1 hcross
  have child := realize_orbit (L:=L) (d:=d) ht h (fun j hj => hpos j hj.le)
  obtain ⟨T,hbuilt,hc,hD,hU⟩ := realize_layer (hpos h le_rfl) hθ ht.2 child (-1)
    (by rw [hval]; simp)
  refine ⟨h+1,T,Branching.depth_le_ceil hL hδ hstep hpos,hbuilt,
    (built_size_degree hbuilt).1,built_degreeLE hbuilt,hc.magnitude,
    fun v _ => hc.incident v,?_⟩
  rw [partition_eq,hU]; ring

#print axioms exact_gap_tree
end
end RelationalCompatibility.TreeWitness
