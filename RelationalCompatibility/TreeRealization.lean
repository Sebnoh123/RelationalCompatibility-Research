import RelationalCompatibility.Graft
import RelationalCompatibility.Branching
import RelationalCompatibility.Nonvanishing

/-! Realize the scalar recurrence by disjoint copies of a child tree.
All lower edges retain their cap angle; only the last layer's edges are tuned. -/
namespace RelationalCompatibility
namespace TreeWitness
open Classical PhaseGraph Branching
noncomputable section

def leaf (a : ℂ) : Rooted where
  V := Unit
  root := ()
  net := ⟨⊥, fun _ => 0⟩
  activity := fun _ => a
  isTree := ⟨SimpleGraph.Connected.of_subsingleton, SimpleGraph.isAcyclic_bot⟩

private theorem leaf_parts (a : ℂ) : D (leaf a) = 1 ∧ U (leaf a) = a := by
  have hr : rest (leaf a) = ∅ := by ext v; cases v; simp [rest, leaf]
  simp only [D, U, hr, partition_empty, mul_one, true_and]
  rfl

private theorem load_leaf (a : ℂ) (v : (leaf a).V) : load (leaf a) v = 0 := by
  simp [load, leaf, edgeAngle]

/-- A new root of activity a, with k disjoint copies of C, one bridge per copy. -/
def layer (C : Rooted) (θ : ℝ) (a : ℂ) : ℕ → Rooted
  | 0 => leaf a
  | k+1 => graft (layer C θ a k) C θ

theorem layer_parts (C : Rooted) (θ : ℝ) (a : ℂ) (k : ℕ) :
    D (layer C θ a k) = (D C + U C)^k ∧
      U (layer C θ a k) = a * (D C + phase θ * U C)^k := by
  induction k with
  | zero => simpa [layer] using leaf_parts a
  | succ k ih => simp only [layer, D_graft, U_graft, ih.1, ih.2, pow_succ, mul_assoc, and_self]

private theorem root_load_layer (C : Rooted) (θ : ℝ) (a : ℂ) (k : ℕ) :
    load (layer C θ a k) (layer C θ a k).root = k * |θ| := by
  induction k with
  | zero => simp [layer, load_leaf]
  | succ k ih =>
    change load (graft (layer C θ a k) C θ) (.inl (layer C θ a k).root) = _
    rw [load_graft_left, if_pos rfl, ih, Nat.cast_succ]; ring

/-- Construction history of a full d-ary tree of the indicated depth.
Identical child assignments on disjoint vertex copies suffice. -/
inductive Built (d : ℕ) : ℕ → Rooted → Prop
  | base (a) : Built d 0 (leaf a)
  | node {n C} (child : Built d n C) (θ a) : Built d (n+1) (layer C θ a d)

structure Good (T : Rooted) (q : ℝ) (d : ℕ) (t : ℝ) : Prop where
  magnitude : ∀ v, ‖T.activity v‖ = q
  incident : ∀ v, load T v ≤ ((d:ℝ)+1)*t
  rootReserve : load T T.root ≤ d*t
  angles : Capped T t

private theorem good_leaf (a : ℂ) {q t : ℝ} (d : ℕ) (ha : ‖a‖ = q) (ht : 0 ≤ t) :
    Good (leaf a) q d t := by
  refine ⟨fun _ => ha, fun v => ?_, ?_, ?_⟩
  · rw [load_leaf]; positivity
  · rw [load_leaf]; positivity
  · intro u v; simp [leaf, edgeAngle, ht]

private theorem good_graft {P Q : Rooted} {d : ℕ} {q t θ : ℝ}
    (hp : Good P q d t) (hq : Good Q q d t) (hθ : θ ∈ Set.Icc 0 t)
    (reserve : load P P.root + |θ| ≤ d*t) : Good (graft P Q θ) q d t := by
  have ht := hθ.1.trans hθ.2
  refine ⟨?_, ?_, ?_, capped_graft hp.angles hq.angles hθ⟩
  · rintro (v|v)
    · exact hp.magnitude v
    · exact hq.magnitude v
  · rintro (v|v)
    · rw [load_graft_left]
      by_cases hv : v = P.root
      · subst v; rw [if_pos rfl]; linarith
      · simpa [hv] using hp.incident v
    · rw [load_graft_right]
      by_cases hv : v = Q.root
      · subst v; rw [if_pos rfl, abs_of_nonneg hθ.1]; linarith [hq.rootReserve, hθ.2]
      · simpa [hv] using hq.incident v
  · change load (graft P Q θ) (.inl P.root) ≤ _
    simpa [load_graft_left] using reserve

private theorem good_layer {C : Rooted} {q t θ : ℝ} {a : ℂ} {d : ℕ}
    (hc : Good C q d t) (ha : ‖a‖ = q) (hθ : θ ∈ Set.Icc 0 t) (k : ℕ) (hk : k ≤ d) :
    Good (layer C θ a k) q d t := by
  induction k with
  | zero => exact good_leaf a d ha (hθ.1.trans hθ.2)
  | succ k ih =>
    apply good_graft (ih (Nat.le_of_succ_le hk)) hc hθ
    rw [root_load_layer, abs_of_nonneg hθ.1]
    calc
      _ = ((k+1:ℕ):ℝ)*θ := by push_cast; ring
      _ ≤ _ := mul_le_mul (by exact_mod_cast hk) hθ.2 hθ.1 (Nat.cast_nonneg d)

/-- D ≠ 0 and U = mD express the requested message without hiding a pole
behind total division. -/
def Realizes (L t : ℝ) (d n : ℕ) (m : ℂ) : Prop :=
  ∃ T : Rooted, Built d n T ∧ Good T (Real.exp (-L)) d t ∧ D T ≠ 0 ∧ U T = m * D T

/-- Turn *any* boundary phase at the next radius into an actual control
assignment. Select the child anew for θ, then rotate just the new root. -/
theorem realize_layer {L t θ x : ℝ} {d n : ℕ} (hx : 0 < x)
    (hθ : θ ∈ Set.Icc 0 t) (htπ : t ≤ Real.pi)
    (child : ∀ m : ℂ, ‖m‖ = Real.exp (-x) → Realizes L t d n m)
    (target : ℂ) (hnorm : ‖target‖ = Real.exp (-L) * amp x θ ^ d) :
    Realizes L t d (n+1) target := by
  obtain ⟨m, hm, hgain⟩ := attained hx ⟨hθ.1, hθ.2.trans htπ⟩
  obtain ⟨C, hbuilt, hc, hD, hU⟩ := child m hm
  let k := (1+phase θ*m)/(1+m)
  have hk : ‖k‖ = amp x θ := hgain
  have hkp : 0 < amp x θ := Real.exp_pos _
  have hk₀ : k^d ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mp (hk.trans_ne hkp.ne'))
  let a := target/k^d
  have ha : ‖a‖ = Real.exp (-L) := by
    dsimp only [a]; rw [norm_div, norm_pow, hk, div_eq_iff (pow_ne_zero _ hkp.ne')]; exact hnorm
  have h₁ : 1+m ≠ 0 := one_add_ne_zero_of_norm_lt_one
    (hm.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)))
  have den : D C + U C = (1+m)*D C := by rw [hU]; ring
  have numer : D C + phase θ * U C = k * (D C + U C) := calc
    _ = (1+phase θ*m)*D C := by rw [hU]; ring
    _ = k * ((1+m)*D C) := by dsimp only [k]; rw [← mul_assoc, div_mul_cancel₀ _ h₁]
    _ = _ := by rw [den]
  have parts := layer_parts C θ a d
  refine ⟨layer C θ a d, .node hbuilt θ a, good_layer hc ha hθ d le_rfl, ?_, ?_⟩
  · rw [parts.1, den]; exact pow_ne_zero _ (mul_ne_zero h₁ hD)
  · rw [parts.2, parts.1, numer, mul_pow, ← mul_assoc, show a*k^d = target from div_mul_cancel₀ _ hk₀]

theorem realize_orbit {L t : ℝ} {d : ℕ} (ht : t ∈ Set.Icc 0 Real.pi) (n : ℕ)
    (hpre : ∀ j < n, 0 < orbit L d t j) (target : ℂ)
    (hnorm : ‖target‖ = Real.exp (-orbit L d t n)) : Realizes L t d n target := by
  induction n generalizing target with
  | zero =>
    obtain ⟨hD,hU⟩ := leaf_parts target
    exact ⟨leaf target, .base _, good_leaf _ d hnorm ht.1, hD.trans_ne one_ne_zero,
      by rw [hU, hD, mul_one]⟩
  | succ n ih =>
    have hx := hpre n (Nat.lt_succ_self _)
    apply realize_layer hx ⟨ht.1, le_rfl⟩ ht.2 (ih (fun j hj => hpre j (Nat.lt_succ_of_lt hj))) target
    simpa only [orbit, if_pos hx, exp_neg_step] using hnorm

theorem supercritical_tree {L B : ℝ} (hL : 0 < L) (hB : criticalBudget L < B) :
    ∃ T : Rooted, (∀ v, ‖T.activity v‖ = Real.exp (-L)) ∧ Capped T Real.pi ∧
      T.net.WithinBudget Finset.univ B ∧ T.net.partition Finset.univ T.activity = 0 := by
  obtain ⟨d,t,δ,_,ht,htπ,hbudget,_,hδ,hstep⟩ := select_degree hL hB
  obtain ⟨h,hpos,hcross⟩ := first_crossing hL hδ hstep
  obtain ⟨θ,hθ,hval⟩ := tune hL (hpos h le_rfl) ht.le hcross
  have child := realize_orbit (L:=L) (d:=d) ⟨ht.le,htπ⟩ h (fun j hj => hpos j hj.le)
  obtain ⟨T,_,hc,hD,hU⟩ := realize_layer (hpos h le_rfl) hθ htπ child (-1)
    (by rw [hval]; simp)
  refine ⟨T,hc.magnitude,fun u v => ⟨(hc.angles u v).1,(hc.angles u v).2.trans htπ⟩,
    fun v _ => (hc.incident v).trans_eq hbudget, ?_⟩
  rw [partition_eq, hU]; ring

/-- R49: a finite cancelling tree with nonnegative capped edge angles and
actual local phases exists exactly above the critical summed incident budget.
The converse implication invokes the existing all-finite-graphs nonvanishing theorem. -/
theorem r49_exact {g B : ℝ} (hg : 1/2 < g) (hg' : g < 1) :
    (∃ (T : Rooted) (α : T.V → ℝ),
      (∀ v, T.activity v = (((1-g)/g : ℝ) : ℂ) * phase (α v)) ∧
      Capped T Real.pi ∧ T.net.WithinBudget Finset.univ B ∧
      T.net.partition Finset.univ T.activity = 0) ↔ criticalBudget (-Real.log ((1-g)/g)) < B := by
  have hg₀ : 0 < g := by linarith
  have hq : 0 < (1-g)/g := div_pos (sub_pos.mpr hg') hg₀
  have hq' : (1-g)/g < 1 := (div_lt_iff₀ hg₀).mpr (by linarith)
  constructor
  · rintro ⟨T,α,ha,_,hb,hzero⟩
    by_contra! h
    apply T.net.r49_nonvanishing hg hg' hb h T.activity _ hzero
    intro u _
    rw [ha, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq,
      phase, Complex.norm_exp_I_mul_ofReal, mul_one]
  · intro h
    obtain ⟨T,hm,hcap,hb,hzero⟩ := supercritical_tree (neg_pos.mpr (Real.log_neg hq hq')) h
    simp only [neg_neg, Real.exp_log hq] at hm
    refine ⟨T, fun v => (T.activity v).arg, fun v => ?_, hcap, hb, hzero⟩
    rw [phase, mul_comm Complex.I, ← hm v, Complex.norm_mul_exp_arg_mul_I]

/-- Feasible incident caps over arbitrary finite induced graphs, without
imposing the additional tree or nonnegative-angle properties of our witness. -/
def successfulBudgets (g : ℝ) : Set ℝ :=
  {B | ∃ (V : Type) (s : Finset V) (G : PhaseGraph V) (z : V → ℂ),
    (∀ v ∈ s, ‖z v‖ = (1-g)/g) ∧ G.WithinBudget s B ∧ G.partition s z = 0}

theorem successfulBudgets_eq {g : ℝ} (hg : 1/2 < g) (hg' : g < 1) :
    successfulBudgets g = Set.Ioi (criticalBudget (-Real.log ((1-g)/g))) := by
  ext B
  constructor
  · rintro ⟨V,s,G,z,hm,hb,hzero⟩
    change _ < B
    by_contra! h
    exact G.r49_nonvanishing hg hg' hb h z hm hzero
  · intro h
    obtain ⟨T,α,ha,_,hb,hzero⟩ := (r49_exact hg hg').2 h
    refine ⟨T.V,Finset.univ,T.net,T.activity,?_,hb,hzero⟩
    intro u _
    have hq : 0 < (1-g)/g := div_pos (sub_pos.mpr hg') (by linarith)
    rw [ha, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq,
      phase, Complex.norm_exp_I_mul_ofReal, mul_one]

theorem r49_infimum {g : ℝ} (hg : 1/2 < g) (hg' : g < 1) :
    sInf (successfulBudgets g) = criticalBudget (-Real.log ((1-g)/g)) ∧
      sInf (successfulBudgets g) ∉ successfulBudgets g := by
  simp [successfulBudgets_eq hg hg', csInf_Ioi]

#print axioms layer_parts
#print axioms good_layer
#print axioms realize_layer
#print axioms realize_orbit
#print axioms supercritical_tree
#print axioms r49_exact
#print axioms successfulBudgets_eq
#print axioms r49_infimum

end
end TreeWitness
end RelationalCompatibility
