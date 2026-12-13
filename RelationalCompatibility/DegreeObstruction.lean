import RelationalCompatibility.TreeRealization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! R56. A degree cap sharpens the local amplification estimate. It is a
sufficient obstruction, not an optimal fixed-degree transition. -/
namespace RelationalCompatibility
namespace DegreeObstruction
open Classical PhaseGraph
noncomputable section

def cap (L x : ℝ) (d : ℕ) := 2 * d * Real.sinh x * Real.sinh ((L - x) / d)

private theorem sinh_support {b y : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y) :
    (y - b) * Real.cosh b ≤ Real.sinh y - Real.sinh b := by
  rcases lt_trichotomy b y with h | rfl | h
  · obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh h
      Real.continuous_sinh.continuousOn (fun u _ => Real.hasDerivAt_sinh u)
    rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at he
    have hc := Real.cosh_le_cosh.mpr (show |b| ≤ |z| by
      simpa only [abs_of_nonneg hb, abs_of_nonneg (hb.trans hz.1.le)] using hz.1.le)
    nlinarith only [he, mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hc)]
  · simp
  · obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh h
      Real.continuous_sinh.continuousOn (fun u _ => Real.hasDerivAt_sinh u)
    rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at he
    have hc := Real.cosh_le_cosh.mpr (show |z| ≤ |b| by
      simpa only [abs_of_nonneg hb, abs_of_nonneg (hy.trans hz.1.le)] using hz.2.le)
    nlinarith only [he, mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hc)]

/-- Supporting-line form of Jensen with up to d terms. The intercept is
nonnegative, so padding the unused slots costs no extra hypothesis. -/
theorem sum_arsinh_le {ι : Type*} (s : Finset ι) (y : ι → ℝ) {a : ℝ} {d : ℕ}
    (ha : 0 ≤ a) (hd : 0 < d) (hcard : s.card ≤ d) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hs : ∑ i ∈ s, y i ≤ d * Real.sinh (a / d)) : ∑ i ∈ s, Real.arsinh (y i) ≤ a := by
  let b := a / d
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hb : 0 ≤ b := div_nonneg ha hd'.le
  let intercept := b * Real.cosh b - Real.sinh b
  have hi : 0 ≤ intercept := by
    have h := sinh_support hb (le_refl 0)
    simp only [Real.sinh_zero] at h; dsimp [intercept]; linarith
  have hline (i) (him : i ∈ s) : Real.arsinh (y i) * Real.cosh b ≤ y i + intercept := by
    have h := sinh_support hb (Real.arsinh_nonneg_iff.mpr (hy i him))
    rw [Real.sinh_arsinh] at h; dsimp [intercept]; linarith
  have hsum := Finset.sum_le_sum hline
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hpad := mul_le_mul_of_nonneg_right (show (s.card : ℝ) ≤ d by exact_mod_cast hcard) hi
  have hem : (d : ℝ) * b = a := by dsimp [b]; field_simp
  apply (mul_le_mul_iff_left₀ (Real.cosh_pos b)).mp
  calc
    _ ≤ _ := hsum
    _ ≤ d * Real.sinh b + d * intercept := add_le_add hs hpad
    _ = _ := by dsimp [intercept]; rw [← hem]; ring

private theorem product_bound {ι : Type*} (s : Finset ι) (θ : ι → ℝ) (m : ι → ℂ)
    {L x : ℝ} {d : ℕ} (hx : x ∈ Set.Ioo 0 L) (hd : 0 < d) (hcard : s.card ≤ d)
    (hm : ∀ i ∈ s, ‖m i‖ ≤ Real.exp (-x)) (hs : ∑ i ∈ s, |θ i| ≤ cap L x d) :
    Real.exp (-L) * ∏ i ∈ s, ‖(1 + phase (θ i) * m i) / (1 + m i)‖ ≤ Real.exp (-x) := by
  let y (i : ι) := |Real.sin (θ i / 2)| / Real.sinh x
  have hc := Real.sinh_pos_iff.mpr hx.1
  have cost : ∑ i ∈ s, y i ≤ d * Real.sinh ((L - x) / d) := calc
    _ ≤ ∑ i ∈ s, |θ i| / (2 * Real.sinh x) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ |θ i / 2| / Real.sinh x := div_le_div_of_nonneg_right Real.abs_sin_le_abs hc.le
        _ = _ := by rw [abs_div, abs_of_pos (zero_lt_two : (0:ℝ)<2)]; ring
    _ = (∑ i ∈ s, |θ i|) / (2 * Real.sinh x) := by simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by unfold cap at hs; linarith only [hs])
  have hj := sum_arsinh_le s y (sub_nonneg.mpr hx.2.le) hd hcard
    (fun i _ => div_nonneg (abs_nonneg _) hc.le) cost
  calc
    _ ≤ Real.exp (-L) * ∏ i ∈ s, Real.exp (Real.arsinh (y i)) := by
      exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun i hi => mobius_phase_le hx.1 (hm i hi) (θ i))) (Real.exp_pos _).le
    _ = Real.exp (-L + ∑ i ∈ s, Real.arsinh (y i)) := by rw [← Real.exp_sum, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

variable {V : Type*} [DecidableEq V] (G : PhaseGraph V)

def DegreeLE (s : Finset V) (d : ℕ) : Prop :=
  ∀ v ∈ s, (s.filter (G.graph.Adj v)).card ≤ d

omit [DecidableEq V] in
private theorem degree_mono {s t : Finset V} {d : ℕ} (h : DegreeLE G s d) (ht : t ⊆ s) :
    DegreeLE G t d := fun v hv =>
  (Finset.card_le_card (Finset.filter_subset_filter _ ht)).trans (h v (ht hv))

private theorem degree_message {s : Finset V} {v : V} (hv : v ∈ s) {L x : ℝ} {d : ℕ}
    (hx : x ∈ Set.Ioo 0 L) (hd : 0 < d) (deg : DegreeLE G s d)
    (budget : G.WithinBudget s (cap L x d))
    (small : G.Controlled (s.erase v) (Real.exp (-L)) (Real.exp (-x)))
    (z : V → ℂ) (hz : ∀ u ∈ s, ‖z u‖ = Real.exp (-L)) :
    ∃ hden : G.partition (s.erase v) z ≠ 0, ‖G.conditionalRatio s z v hden‖ ≤ Real.exp (-x) := by
  let t := s.erase v
  let θ (u : V) := G.edgeAngle s(v, u)
  let n := t.filter (G.graph.Adj v)
  have hn : n ⊆ t := Finset.filter_subset ..
  have ht : t ⊆ s := Finset.erase_subset v s
  have hcard : n.card ≤ d :=
    (Finset.card_le_card (Finset.filter_subset_filter _ ht)).trans (deg v hv)
  have hz' (u) (hu : u ∈ t) := hz u (ht hu)
  have hr := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx.1)
  obtain ⟨m, hm, he⟩ := G.partition_twist_product small hr θ z hz' n hn
  have hshift : G.partition t (G.shift v z) = G.partition t (twistOn θ n z) := by
    apply G.partition_congr
    intro u hu
    change phase (θ u) * z u = twistOn θ n z u
    by_cases h : G.graph.Adj v u
    · simp [twistOn, show u ∈ n from Finset.mem_filter.mpr ⟨hu,h⟩]
    · have hnot : u ∉ n := fun hu => h (Finset.mem_filter.mp hu).2
      simp [twistOn, hnot, θ, edgeAngle, SimpleGraph.mem_edgeSet, h, phase]
  have hsum := (Finset.sum_le_sum_of_subset_of_nonneg (hn.trans ht)
    (fun u _ _ => abs_nonneg (θ u))).trans (budget v hv)
  have hden := (small z hz').1
  refine ⟨hden, ?_⟩
  have hratio : G.conditionalRatio s z v hden =
      z v * ∏ u ∈ n, (1 + phase (θ u) * m u) / (1 + m u) := by
    change z v * G.partition t (G.shift v z) / G.partition t z = _
    rw [hshift, he, div_eq_iff hden, mul_assoc]
  rw [hratio, Complex.norm_mul, hz v hv, Complex.norm_prod]
  exact product_bound n θ m hx hd hcard hm hsum

theorem degree_controlled (s : Finset V) {L x : ℝ} {d : ℕ} (hx : x ∈ Set.Ioo 0 L)
    (hd : 0 < d) : DegreeLE G s d → G.WithinBudget s (cap L x d) →
      G.Controlled s (Real.exp (-L)) (Real.exp (-x)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro deg hb z hz
    have ratios (v) (hv : v ∈ s) := degree_message G hv hx hd deg hb
      (ih _ (Finset.erase_ssubset hv) (degree_mono G deg (Finset.erase_subset v s)) (hb.erase G v))
      z hz
    refine ⟨?_, ratios⟩
    rcases s.eq_empty_or_nonempty with h | ⟨v,hv⟩
    · simp [h]
    · obtain ⟨hden,hm⟩ := ratios v hv
      rw [G.partition_factor hv z hden]
      exact mul_ne_zero (one_add_ne_zero_of_norm_lt_one
        (hm.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx.1)))) hden

private theorem root_interior {L x : ℝ} (hL : 0 < L) (hx : x + Real.tanh x = L) :
    x ∈ Set.Ioo 0 L ∧ criticalBudget L = 2 * (L-x) * Real.sinh x := by
  obtain ⟨y,hy,_,he,hunique⟩ := criticalBudget_attained hL
  obtain rfl := hunique x hx
  exact ⟨hy, he⟩

theorem r56_nonvanishing {s : Finset V} {L x B : ℝ} {d : ℕ}
    (hL : 0 < L) (hx : x + Real.tanh x = L) (hd : 0 < d) (deg : DegreeLE G s d)
    (hb : G.WithinBudget s B) (hcap : B ≤ cap L x d)
    (z : V → ℂ) (hz : ∀ u ∈ s, ‖z u‖ = Real.exp (-L)) : G.partition s z ≠ 0 :=
  (degree_controlled G s (root_interior hL hx).1 hd deg
    (fun v hv => (hb v hv).trans hcap) z hz).1

private theorem sinh_cubic {y : ℝ} (hy : 0 ≤ y) : y + y^3/6 ≤ Real.sinh y := by
  have h := sum_le_hasSum (Finset.range 2) (fun n _ => by positivity) (Real.hasSum_sinh y)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h

theorem cap_lower {L x : ℝ} {d : ℕ} (hL : 0 < L) (hx : x + Real.tanh x = L) (hd : 0 < d) :
    criticalBudget L + Real.sinh x * (L-x)^3 / (3*(d:ℝ)^2) ≤ cap L x d := by
  obtain ⟨hxI, he⟩ := root_interior hL hx
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hc := Real.sinh_pos_iff.mpr hxI.1
  have h := mul_le_mul_of_nonneg_left
    (sinh_cubic (div_nonneg (sub_nonneg.mpr hxI.2.le) hd'.le)) (by positivity : 0 ≤ 2*(d:ℝ)*Real.sinh x)
  rw [he]
  apply le_trans (le_of_eq _) h
  field_simp [hd'.ne']
  ring

theorem degree_gap {s : Finset V} {L x ε : ℝ} {d : ℕ} (hL : 0 < L) (hx : x + Real.tanh x = L)
    (hd : 0 < d) (deg : DegreeLE G s d) (hb : G.WithinBudget s (criticalBudget L + ε))
    (z : V → ℂ) (hz : ∀ u ∈ s, ‖z u‖ = Real.exp (-L)) (zero : G.partition s z = 0) :
    Real.sinh x * (L-x)^3 / (3*(d:ℝ)^2) < ε := by
  have hcrit : cap L x d < criticalBudget L + ε := by
    by_contra! h
    exact r56_nonvanishing G hL hx hd deg hb h z hz zero
  linarith only [(cap_lower hL hx hd).trans_lt hcrit]

def maxDegree (s : Finset V) : ℕ := s.sup fun v => (s.filter (G.graph.Adj v)).card

/-- The actual maximum degree, not an arbitrary loose upper bound. -/
theorem r56_necessary_degree {s : Finset V} {L x ε : ℝ} (hL : 0 < L) (hx : x + Real.tanh x = L)
    (hb : G.WithinBudget s (criticalBudget L + ε)) (z : V → ℂ)
    (hz : ∀ u ∈ s, ‖z u‖ = Real.exp (-L)) (zero : G.partition s z = 0) :
    Real.sqrt (Real.sinh x * (L-x)^3 / (3*ε)) < (maxDegree G s : ℝ) := by
  let d := maxDegree G s
  have dg : DegreeLE G s d := fun v hv => Finset.le_sup (f := fun u => (s.filter (G.graph.Adj u)).card) hv
  obtain ⟨hxI,_⟩ := root_interior hL hx
  have hd : 0 < d := by
    by_contra! h
    have hb₀ : G.WithinBudget s 0 := (G.withinBudget_iff_neighbors s 0).mpr (by
      intro v hv
      have hem := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ((dg v hv).trans h))
      simp [hem])
    have hc₀ : 0 ≤ 2 * (L - x) * Real.sinh x :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hxI.2.le)) (Real.sinh_nonneg_iff.mpr hxI.1.le)
    exact (G.controlled_of_budget s hxI.1 (fun v hv => (hb₀ v hv).trans hc₀) z hz).1 zero
  have gap := degree_gap G hL hx hd dg hb z hz zero
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have ha := sub_pos.mpr hxI.2
  have hc := Real.sinh_pos_iff.mpr hxI.1
  have hε : 0 < ε := lt_trans (by positivity) gap
  have hsq : Real.sinh x * (L-x)^3 / (3*ε) < (d:ℝ)^2 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have h := (div_lt_iff₀ (by positivity)).mp gap
    linarith only [h]
  exact (Real.sqrt_lt' hd').mpr hsq

theorem r56_size {s : Finset V} {L x ε : ℝ} (hL : 0 < L) (hx : x + Real.tanh x = L)
    (hb : G.WithinBudget s (criticalBudget L + ε)) (z : V → ℂ)
    (hz : ∀ u ∈ s, ‖z u‖ = Real.exp (-L)) (zero : G.partition s z = 0) :
    1 + Real.sqrt (Real.sinh x * (L-x)^3 / (3*ε)) < (s.card : ℝ) := by
  have h := r56_necessary_degree G hL hx hb z hz zero
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp at zero
  have hdeg : maxDegree G s ≤ s.card - 1 := Finset.sup_le fun v hv => by
    have hsub : s.filter (G.graph.Adj v) ⊆ s.erase v := by
      intro u hu
      obtain ⟨hu,ha⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_erase.mpr ⟨ha.ne.symm, hu⟩
    simpa [Finset.card_erase_of_mem hv] using Finset.card_le_card hsub
  have hN := Finset.card_pos.mpr hn
  have hcard : (maxDegree G s : ℝ) + 1 ≤ s.card := by
    exact_mod_cast (show maxDegree G s + 1 ≤ s.card by omega)
  linarith

/-- Orders of finite graphs admitting cancellation, not just orders of regular trees. -/
def successfulOrders (L B : ℝ) : Set ℕ :=
  {n | ∃ (W : Type) (s : Finset W) (G : PhaseGraph W) (z : W → ℂ),
    s.card = n ∧ (∀ u ∈ s, ‖z u‖ = Real.exp (-L)) ∧ G.WithinBudget s B ∧ G.partition s z = 0}

/-- R49 makes the set nonempty for every positive excess. Its natural-number
infimum is then an attained minimum, so the strict size bound survives. -/
theorem r56_minimum_order {L x ε : ℝ} (hL : 0 < L) (hx : x + Real.tanh x = L) (hε : 0 < ε) :
    1 + Real.sqrt (Real.sinh x * (L-x)^3 / (3*ε)) <
      ((sInf (successfulOrders L (criticalBudget L + ε)) : ℕ) : ℝ) := by
  obtain ⟨T,hm,_,hb,hzero⟩ := TreeWitness.supercritical_tree hL
    (show criticalBudget L < criticalBudget L + ε by linarith)
  have hn : (successfulOrders L (criticalBudget L + ε)).Nonempty :=
    ⟨Fintype.card T.V, T.V, Finset.univ, T.net, T.activity, Finset.card_univ,
      fun v _ => hm v, hb, hzero⟩
  obtain ⟨W,s,G,z,he,hmag,hbudget,hZ⟩ := Nat.sInf_mem hn
  rw [← he]
  exact r56_size G hL hx hbudget z hmag hZ

#print axioms sum_arsinh_le
#print axioms degree_controlled
#print axioms r56_nonvanishing
#print axioms cap_lower
#print axioms degree_gap
#print axioms r56_necessary_degree
#print axioms r56_size
#print axioms r56_minimum_order

end
end DegreeObstruction
end RelationalCompatibility
