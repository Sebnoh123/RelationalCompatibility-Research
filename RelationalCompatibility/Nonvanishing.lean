import RelationalCompatibility.Partition
import RelationalCompatibility.Mobius
import RelationalCompatibility.CriticalBudget

/-! Finite-graph nonvanishing for R49. This module does not construct
supercritical trees. All ratios of partition values require a nonzero denominator. -/

namespace RelationalCompatibility.PhaseGraph
noncomputable section
variable {V : Type*} [DecidableEq V] (G : PhaseGraph V)

def conditionalRatio (s : Finset V) (z : V → ℂ) (v : V)
    (_ : G.partition (s.erase v) z ≠ 0) : ℂ :=
  z v * G.partition (s.erase v) (G.shift v z) / G.partition (s.erase v) z

/-- Factored deletion, now with the certificate missing from a purely formal division. -/
theorem partition_factor {s : Finset V} {v : V} (hv : v ∈ s) (z : V → ℂ)
    (hd : G.partition (s.erase v) z ≠ 0) :
    G.partition s z = (1 + G.conditionalRatio s z v hd) * G.partition (s.erase v) z := by
  rw [G.partition_delete hv z, add_mul, one_mul, conditionalRatio, div_mul_cancel₀ _ hd]

/-- The exact one-neighbor multiplier. The first denominator is certified by hd;
the Möbius denominator is certified separately by h₁. -/
theorem partition_modify_factor {s : Finset V} {v : V} (hv : v ∈ s) (z : V → ℂ) (w : ℂ)
    (hd : G.partition (s.erase v) z ≠ 0) (h₁ : 1 + G.conditionalRatio s z v hd ≠ 0) :
    G.partition s (Function.update z v (w * z v)) =
      (1 + w * G.conditionalRatio s z v hd) / (1 + G.conditionalRatio s z v hd) *
        G.partition s z := by
  let R := G.conditionalRatio s z v hd
  let D := G.partition (s.erase v) z
  have hnum : R * D = z v * G.partition (s.erase v) (G.shift v z) := div_mul_cancel₀ _ hd
  calc
    _ = (1 + w * R) * D := by rw [G.partition_modify hv z w, ← hnum]; ring
    _ = (1 + w * R) / (1 + R) * ((1 + R) * D) := by
      rw [← mul_assoc, div_mul_cancel₀ _ h₁]
    _ = _ := by rw [G.partition_factor hv z hd]

/-- Simultaneous invariant. Every assignment of the permitted moduli is covered,
not merely the original assignment. Activities outside s are unconstrained. -/
def Controlled (s : Finset V) (q r : ℝ) : Prop :=
  ∀ z : V → ℂ, (∀ u ∈ s, ‖z u‖ = q) →
    G.partition s z ≠ 0 ∧ ∀ v ∈ s, ∃ hd : G.partition (s.erase v) z ≠ 0,
      ‖G.conditionalRatio s z v hd‖ ≤ r

/-- Rotate precisely the activities in t. -/
def twistOn (θ : V → ℝ) (t : Finset V) (z : V → ℂ) (u : V) : ℂ :=
  if u ∈ t then phase (θ u) * z u else z u

private theorem norm_twistOn (θ : V → ℝ) (t : Finset V) (z : V → ℂ) (u : V) :
    ‖twistOn θ t z u‖ = ‖z u‖ := by
  by_cases hu : u ∈ t
  · rw [twistOn, if_pos hu]
    exact norm_unit_mul _ _ (Complex.norm_exp_I_mul_ofReal _)
  · simp [twistOn, hu]

private theorem twistOn_insert (θ : V → ℝ) (z : V → ℂ) {a : V} {t : Finset V} (ha : a ∉ t) :
    twistOn θ (insert a t) z =
      Function.update (twistOn θ t z) a (phase (θ a) * twistOn θ t z a) := by
  funext u
  by_cases hu : u = a
  · subst u; simp [twistOn, ha]
  · simp [twistOn, hu]

/-- Telescope on an already controlled smaller graph. The message at a is the
conditional ratio at a *after the preceding twists*, not the original ratio.
The equality is multiplicative so there is no quotient of uncertified values. -/
theorem partition_twist_product {s : Finset V} {q r : ℝ} (ctrl : G.Controlled s q r) (hr : r < 1)
    (θ : V → ℝ) (z : V → ℂ) (hz : ∀ u ∈ s, ‖z u‖ = q) (t : Finset V) (ht : t ⊆ s) :
    ∃ m : V → ℂ, (∀ u ∈ t, ‖m u‖ ≤ r) ∧
      G.partition s (twistOn θ t z) =
        (∏ u ∈ t, (1 + phase (θ u) * m u) / (1 + m u)) * G.partition s z := by
  induction t using Finset.induction_on with
  | empty =>
    have hy : twistOn θ ∅ z = z := by funext u; simp [twistOn]
    exact ⟨fun _ => 0, by simp, by simp [hy]⟩
  | @insert a t ha ih =>
    obtain ⟨haS, htS⟩ := Finset.insert_subset_iff.mp ht
    obtain ⟨m, hm, he⟩ := ih htS
    let y := twistOn θ t z
    have hy (u) (hu : u ∈ s) : ‖y u‖ = q := (norm_twistOn θ t z u).trans (hz u hu)
    obtain ⟨hd, hR⟩ := (ctrl y hy).2 a haS
    let R := G.conditionalRatio s y a hd
    have h₁ : 1 + R ≠ 0 := one_add_ne_zero_of_norm_lt_one (hR.trans_lt hr)
    let m' := Function.update m a R
    have hat : m' a = R := Function.update_self ..
    have hold (u) (hu : u ∈ t) : m' u = m u :=
      Function.update_of_ne (show u ≠ a from fun h => ha (h ▸ hu)) ..
    refine ⟨m', ?_, ?_⟩
    · intro u hu
      obtain rfl | hu := Finset.mem_insert.mp hu
      · rw [hat]; exact hR
      · rw [hold u hu]; exact hm u hu
    · have hp : (∏ u ∈ t, (1 + phase (θ u) * m' u) / (1 + m' u)) =
          ∏ u ∈ t, (1 + phase (θ u) * m u) / (1 + m u) := by
        exact Finset.prod_congr rfl fun u hu => by rw [hold u hu]
      calc
        _ = (1 + phase (θ a) * R) / (1 + R) * G.partition s y := by
          rw [twistOn_insert θ z ha]
          exact G.partition_modify_factor haS y _ hd h₁
        _ = _ := by
          change G.partition s y = _ at he
          rw [he, Finset.prod_insert ha, hp, hat, mul_assoc]

/-- Use the smaller-graph invariant to bound the actual conditional ratio at v.
Only neighbors are twisted. In particular, disconnected and isolated vertices
require no special-case nonzero assumptions. -/
private theorem bound_at_vertex {s : Finset V} {v : V} (hv : v ∈ s) {L x : ℝ} (hx : 0 < x)
    (small : G.Controlled (s.erase v) (Real.exp (-L)) (Real.exp (-x)))
    (hbudget : G.WithinBudget s (2 * (L - x) * Real.sinh x))
    (z : V → ℂ) (hz : ∀ u ∈ s, ‖z u‖ = Real.exp (-L)) :
    ∃ hd : G.partition (s.erase v) z ≠ 0, ‖G.conditionalRatio s z v hd‖ ≤ Real.exp (-x) := by
  classical
  let t := s.erase v
  let θ (u : V) := G.edgeAngle s(v, u)
  let neighbors := t.filter (G.graph.Adj v)
  have hsub : neighbors ⊆ t := Finset.filter_subset ..
  have ht : t ⊆ s := Finset.erase_subset v s
  have hz' (u) (hu : u ∈ t) := hz u (ht hu)
  have hd := (small z hz').1
  have hr : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  obtain ⟨m, hm, htel⟩ := G.partition_twist_product small hr θ z hz' neighbors hsub
  have hshift : G.partition t (G.shift v z) = G.partition t (twistOn θ neighbors z) := by
    apply G.partition_congr
    intro u hu
    change phase (θ u) * z u = twistOn θ neighbors z u
    by_cases hadj : G.graph.Adj v u
    · have hin : u ∈ neighbors := Finset.mem_filter.mpr ⟨hu, hadj⟩
      simp [twistOn, hin]
    · have hout : u ∉ neighbors := fun h => hadj (Finset.mem_filter.mp h).2
      have hzero : θ u = 0 := by simp [θ, edgeAngle, SimpleGraph.mem_edgeSet, hadj]
      simp [twistOn, hout, hzero, phase]
  have hsum : ∑ u ∈ neighbors, |θ u| ≤ 2 * (L - x) * Real.sinh x :=
    (Finset.sum_le_sum_of_subset_of_nonneg (hsub.trans ht) (fun u _ _ => abs_nonneg (θ u))).trans
      (hbudget v hv)
  refine ⟨hd, ?_⟩
  have he : G.conditionalRatio s z v hd =
      z v * ∏ u ∈ neighbors, (1 + phase (θ u) * m u) / (1 + m u) := by
    change (z v * G.partition t (G.shift v z)) / G.partition t z = _
    rw [hshift, htel, div_eq_iff hd, mul_assoc]
  rw [he, Complex.norm_mul, hz v hv, Complex.norm_prod]
  exact incident_product_bound neighbors θ m hx hm hsum

/-- Strong induction on the vertex count, for *all* activity assignments.
The base polynomial is one. For each v, first obtain the bound on its ratio
from strictly smaller graphs; only then deduce nonvanishing on s. -/
theorem controlled_of_budget (s : Finset V) {L x : ℝ} (hx : 0 < x) :
    G.WithinBudget s (2 * (L - x) * Real.sinh x) →
      G.Controlled s (Real.exp (-L)) (Real.exp (-x)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hb z hz
    have ratios (v) (hv : v ∈ s) := G.bound_at_vertex hv hx
      (ih (s.erase v) (Finset.erase_ssubset hv) (hb.erase G v)) hb z hz
    refine ⟨?_, ratios⟩
    rcases s.eq_empty_or_nonempty with h | ⟨v, hv⟩
    · simp [h]
    · obtain ⟨hd, hR⟩ := ratios v hv
      have hr : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
      rw [G.partition_factor hv z hd]
      exact mul_ne_zero (one_add_ne_zero_of_norm_lt_one (hR.trans_lt hr)) hd

/-- At or below the variational critical budget, the common radius comes from
the interior maximizer. The conclusion supplies both nonvanishing and every
conditional-ratio bound, uniformly in the activities. -/
theorem controlled_at_critical {s : Finset V} {B L : ℝ} (hL : 0 < L)
    (hb : G.WithinBudget s B) (hcrit : B ≤ criticalBudget L) :
    ∃ x ∈ Set.Ioo 0 L, x + Real.tanh x = L ∧ G.Controlled s (Real.exp (-L)) (Real.exp (-x)) := by
  obtain ⟨x, hx, hroot, he, _⟩ := criticalBudget_attained hL
  refine ⟨x, hx, hroot, G.controlled_of_budget s hx.1 (fun v hv => ?_)⟩
  exact (hb v hv).trans (he ▸ hcrit)

/-- The nonvanishing direction of R49 in the source parameters:
1/2 < g < 1, q = (1-g)/g, L = -log q. No bound on size or degree,
no sign restriction on the angles, and no loss at B = B_c. -/
theorem r49_nonvanishing {s : Finset V} {g B : ℝ} (hg : 1 / 2 < g) (hg' : g < 1)
    (hb : G.WithinBudget s B) (hcrit : B ≤ criticalBudget (-Real.log ((1 - g) / g)))
    (z : V → ℂ) (hz : ∀ u ∈ s, ‖z u‖ = (1 - g) / g) : G.partition s z ≠ 0 := by
  have hg₀ : 0 < g := by linarith
  have hq : 0 < (1 - g) / g := div_pos (sub_pos.mpr hg') hg₀
  have hq' : (1 - g) / g < 1 := (div_lt_iff₀ hg₀).mpr (by linarith)
  obtain ⟨_, _, _, control⟩ := G.controlled_at_critical (neg_pos.mpr (Real.log_neg hq hq')) hb hcrit
  exact (control z (by simpa only [neg_neg, Real.exp_log hq] using hz)).1

#print axioms partition_factor
#print axioms partition_modify_factor
#print axioms norm_twistOn
#print axioms twistOn_insert
#print axioms partition_twist_product
#print axioms bound_at_vertex
#print axioms controlled_of_budget
#print axioms controlled_at_critical
#print axioms r49_nonvanishing

end
end RelationalCompatibility.PhaseGraph
