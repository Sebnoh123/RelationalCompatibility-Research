import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Sym

/-! The R49 partition polynomial, evaluated on the graph induced by a finite
vertex set. Deletion changes this set, not the ambient type of activities.
All identities in this module are division-free, including at a zero of Z. -/

namespace RelationalCompatibility

/-- Real angles live on unordered pairs. Labels off the graph are ignored. -/
structure PhaseGraph (V : Type*) where
  graph : SimpleGraph V
  angle : Sym2 V → ℝ

namespace PhaseGraph
noncomputable section
variable {V : Type*} (G : PhaseGraph V)

/-- Extend the edge angles by zero on nonedges, including the diagonal. -/
def edgeAngle (e : Sym2 V) : ℝ := by
  classical exact if e ∈ G.graph.edgeSet then G.angle e else 0

def phase (θ : ℝ) : ℂ := Complex.exp (Complex.I * θ)

def shift (v : V) (z : V → ℂ) (u : V) : ℂ := phase (G.edgeAngle s(v, u)) * z u

private def interaction (t : Finset V) : ℂ := ∏ e ∈ t.sym2, phase (G.edgeAngle e)

private def weight (z : V → ℂ) (t : Finset V) : ℂ := (∏ u ∈ t, z u) * G.interaction t

/-- Z on the induced graph: sum over occupied subsets, with one activity per
occupied vertex and one complex phase per occupied unordered edge. -/
def partition (s : Finset V) (z : V → ℂ) : ℂ := ∑ t ∈ s.powerset, G.weight z t

open Classical in
/-- Agreement with the source formula: the edge product uses the original
labels, restricted to graph edges with both endpoints occupied, exactly once. -/
theorem partition_eq_subset_sum (s : Finset V) (z : V → ℂ) :
    G.partition s z = ∑ t ∈ s.powerset, (∏ u ∈ t, z u) *
      ∏ e ∈ t.sym2 with e ∈ G.graph.edgeSet, phase (G.angle e) := by
  apply Finset.sum_congr rfl
  intro t _
  unfold weight interaction
  rw [Finset.prod_filter]
  apply congrArg ((∏ u ∈ t, z u) * ·)
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : e ∈ G.graph.edgeSet <;> simp [edgeAngle, he, phase]

@[simp] theorem partition_empty (z : V → ℂ) : G.partition ∅ z = 1 := by
  simp [partition, weight, interaction]

theorem partition_congr {s : Finset V} {z y : V → ℂ} (h : ∀ u ∈ s, z u = y u) :
    G.partition s z = G.partition s y := by
  apply Finset.sum_congr rfl
  intro t ht
  exact congrArg (· * G.interaction t) (Finset.prod_congr rfl fun u hu =>
    h u (Finset.mem_powerset.mp ht hu))

variable [DecidableEq V]

private theorem interaction_insert {t : Finset V} {v : V} (hv : v ∉ t) :
    G.interaction (insert v t) =
      (∏ u ∈ t, phase (G.edgeAngle s(v, u))) * G.interaction t := by
  have hdiag : phase (G.edgeAngle s(v, v)) = 1 := by
    simp [edgeAngle, phase]
  unfold interaction
  rw [← Finset.cons_eq_insert v t hv, Finset.sym2_cons, Finset.prod_disjUnion, Finset.prod_map]
  simp [Finset.cons_eq_insert, Finset.prod_insert hv, hdiag]

private theorem weight_insert {t : Finset V} {v : V} (hv : v ∉ t) (z : V → ℂ) :
    G.weight z (insert v t) = z v * G.weight (G.shift v z) t := by
  simp only [weight, Finset.prod_insert hv, G.interaction_insert hv, shift, Finset.prod_mul_distrib]
  ac_rfl

/-- Split the powerset into t not containing v and insert v t. No quotient
and no nonvanishing hypothesis occurs in the resulting deletion identity. -/
theorem partition_delete {s : Finset V} {v : V} (hv : v ∈ s) (z : V → ℂ) :
    G.partition s z = G.partition (s.erase v) z + z v * G.partition (s.erase v) (G.shift v z) := by
  unfold partition
  conv_lhs => rw [← Finset.insert_erase hv, Finset.sum_powerset_insert (Finset.notMem_erase v s)]
  rw [Finset.mul_sum]
  apply congrArg (_ + ·)
  exact Finset.sum_congr rfl fun t ht => G.weight_insert
    (fun h => Finset.notMem_erase v s (Finset.mem_powerset.mp ht h)) z

/-- Multiaffinity at v. Scaling that activity by any w (even zero) scales only
the occupied contribution; the two smaller evaluations need not be nonzero. -/
theorem partition_modify {s : Finset V} {v : V} (hv : v ∈ s) (z : V → ℂ) (w : ℂ) :
    G.partition s (Function.update z v (w * z v)) =
      G.partition (s.erase v) z + w * (z v * G.partition (s.erase v) (G.shift v z)) := by
  have hsame (u) (hu : u ∈ s.erase v) : Function.update z v (w * z v) u = z u :=
    Function.update_of_ne (Finset.mem_erase.mp hu).1 ..
  have hshift : G.partition (s.erase v) (G.shift v (Function.update z v (w * z v))) =
      G.partition (s.erase v) (G.shift v z) :=
    G.partition_congr (fun u hu => congrArg (phase (G.edgeAngle s(v, u)) * ·) (hsame u hu))
  rw [G.partition_delete hv, G.partition_congr hsame, Function.update_self, hshift]
  ac_rfl

theorem norm_unit_mul (w z : ℂ) (hw : ‖w‖ = 1) : ‖w * z‖ = ‖z‖ := by
  rw [Complex.norm_mul, hw, one_mul]

/-- The incident budget on the induced graph. Summing over all active vertices
is exactly summing over neighbors since nonedges have angle zero. -/
def WithinBudget (s : Finset V) (B : ℝ) : Prop :=
  ∀ v ∈ s, ∑ u ∈ s, |G.edgeAngle s(v, u)| ≤ B

omit [DecidableEq V] in
open Classical in
theorem withinBudget_iff_neighbors (s : Finset V) (B : ℝ) : G.WithinBudget s B ↔
    ∀ v ∈ s, ∑ u ∈ s with G.graph.Adj v u, |G.angle s(v, u)| ≤ B := by
  have he (v : V) : (∑ u ∈ s, |G.edgeAngle s(v, u)|) =
      ∑ u ∈ s with G.graph.Adj v u, |G.angle s(v, u)| := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : G.graph.Adj v u <;> simp [edgeAngle, SimpleGraph.mem_edgeSet, h]
  simp only [WithinBudget, he]

theorem WithinBudget.erase {s : Finset V} {B : ℝ} (h : G.WithinBudget s B) (v : V) :
    G.WithinBudget (s.erase v) B := by
  intro a ha
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset v s)
    (fun u _ _ => abs_nonneg (G.edgeAngle s(a, u)))).trans (h a (Finset.mem_of_mem_erase ha))

#print axioms partition_empty
#print axioms partition_eq_subset_sum
#print axioms partition_congr
#print axioms interaction_insert
#print axioms weight_insert
#print axioms partition_delete
#print axioms partition_modify
#print axioms norm_unit_mul
#print axioms withinBudget_iff_neighbors
#print axioms WithinBudget.erase

end
end PhaseGraph
end RelationalCompatibility
