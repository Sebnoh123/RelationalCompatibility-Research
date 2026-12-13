import RelationalCompatibility.SectorOverlap

/-! Independent networks on a disjoint sum. State tensors use the canonical
reordering of the two parties' product bases, not extra graph interactions. -/
namespace RelationalCompatibility.Sector
open Classical PhaseGraph ComplexConjugate
noncomputable section
variable {V W : Type*}

def join (a : Control V) (b : Control W) : Control (V ⊕ W) where
  localAngle := Sum.elim a.localAngle b.localAngle
  edge := Sym2.lift ⟨fun u v => match u,v with
    | .inl i, .inl j => a.edge s(i,j)
    | .inr i, .inr j => b.edge s(i,j)
    | _, _ => 0, by rintro (i|i) (j|j) <;> simp [Sym2.eq_swap]⟩

theorem join_reference : join (reference V) (reference W) = reference (V ⊕ W) := by
  unfold join reference
  congr 1
  · funext u; cases u <;> rfl
  · funext e; induction e using Sym2.inductionOn with
    | _ u v => cases u <;> cases v <;> rfl

private theorem pair_twice (H : PhaseGraph V) (s : Finset V) :
    2 * (∑ e ∈ s.sym2, H.edgeAngle e) = ∑ u ∈ s, ∑ v ∈ s, H.edgeAngle s(u,v) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert u s hu ih =>
    have diag : H.edgeAngle s(u,u) = 0 := by simp [edgeAngle]
    have flip (v : V) : H.edgeAngle s(v,u) = H.edgeAngle s(u,v) := congrArg _ (Sym2.eq_swap ..)
    conv_lhs => rw [← Finset.cons_eq_insert u s hu, Finset.sym2_cons,
      Finset.sum_disjUnion, Finset.sum_map, Finset.cons_eq_insert, Finset.sum_insert hu]
    simp only [Sym2.mkEmbedding_apply, Finset.sum_insert hu, diag, zero_add, Finset.sum_add_distrib]
    simp_rw [flip]
    linarith only [ih]

private def rows (G : SimpleGraph V) (a : Control V) (s : Finset V) :=
  ∑ u ∈ s, ∑ v ∈ s, (network G a).edgeAngle s(u,v)

private theorem energy_twice (G : SimpleGraph V) (a : Control V) (s : Finset V) :
    2 * energy G a s = 2 * (∑ u ∈ s, a.localAngle u) + rows G a s := by
  rw [energy, mul_add, pair_twice]; rfl

private theorem edge_join_ll (G : SimpleGraph V) (H : SimpleGraph W)
    (a : Control V) (b : Control W) (u v : V) :
    (network (G.sum H) (join a b)).edgeAngle s(.inl u,.inl v) = (network G a).edgeAngle s(u,v) := by
  simp [network, edgeAngle, SimpleGraph.mem_edgeSet, join]

private theorem edge_join_rr (G : SimpleGraph V) (H : SimpleGraph W)
    (a : Control V) (b : Control W) (u v : W) :
    (network (G.sum H) (join a b)).edgeAngle s(.inr u,.inr v) = (network H b).edgeAngle s(u,v) := by
  simp [network, edgeAngle, SimpleGraph.mem_edgeSet, join]

theorem energy_join (G : SimpleGraph V) (H : SimpleGraph W)
    (a : Control V) (b : Control W) (s : Finset V) (t : Finset W) :
    energy (G.sum H) (join a b) (s.disjSum t) = energy G a s + energy H b t := by
  have localPart : (∑ u ∈ s.disjSum t, (join a b).localAngle u) =
      (∑ u ∈ s, a.localAngle u) + ∑ v ∈ t, b.localAngle v := Finset.sum_disjSum ..
  have hrows : rows (G.sum H) (join a b) (s.disjSum t) = rows G a s + rows H b t := by
    unfold rows
    simp only [Finset.sum_disjSum, edge_join_ll, edge_join_rr]
    simp [network, edgeAngle, SimpleGraph.mem_edgeSet, join]
  have h := energy_twice (G.sum H) (join a b) (s.disjSum t)
  rw [localPart, hrows] at h
  linarith only [h, energy_twice G a s, energy_twice H b t]

variable [Fintype V] [Fintype W]

theorem weight_join (g : ℝ) (s : Finset V) (t : Finset W) :
    weight g (s.disjSum t) = weight g s * weight g t := by
  have hs := Finset.card_le_univ s
  have ht := Finset.card_le_univ t
  simp only [weight, Fintype.card_sum, Finset.card_disjSum]
  rw [show Fintype.card V + Fintype.card W - (s.card+t.card) =
    (Fintype.card V-s.card)+(Fintype.card W-t.card) by omega, pow_add, pow_add]; ring

/-- Coordinate form of the tensor product of the actual joint states. -/
theorem record_tensor {g : ℝ} (hg : g ∈ Set.Icc 0 1) (G : SimpleGraph V) (H : SimpleGraph W)
    (a : Control V) (b : Control W) (s u : Finset V) (t v : Finset W) :
    record (G.sum H) g (join a b) (s.disjSum t,u.disjSum v) =
      record G g a (s,u) * record H g b (t,v) := by
  by_cases h : s = u <;> by_cases k : t = v <;>
    simp [record, state, h, k, amplitude, weight_join, energy_join, phase_add,
      Real.sqrt_mul (weight_nonneg hg _), mul_mul_mul_comm]

/-- Overlap factorization on the actual disjoint-union phase graph. -/
theorem overlap_tensor {g : ℝ} (hg : g ∈ Set.Icc 0 1) (G : SimpleGraph V) (H : SimpleGraph W)
    (a a' : Control V) (b b' : Control W) :
    overlap (G.sum H) g (join a b) (join a' b') = overlap G g a a' * overlap H g b b' := by
  simp only [overlap_sum hg, energy_relative]
  let e := (Finset.sumEquiv (α:=V) (β:=W)).toEquiv.symm
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  change (weight g (s.disjSum t) : ℂ) * phase (energy (G.sum H) (join a' b') (s.disjSum t) -
    energy (G.sum H) (join a b) (s.disjSum t)) = _
  rw [weight_join, energy_join, energy_join,
    show energy G a' s + energy H b' t - (energy G a s + energy H b t) =
      (energy G a' s-energy G a s) + (energy H b' t-energy H b t) by ring, phase_add]
  push_cast; ring

/-- At any vertex only the pairwise difference from *its own* copy is charged.
In particular there is no factor of two from adding preparation costs. -/
theorem pairBudget_join {B : ℝ} {G : SimpleGraph V} {H : SimpleGraph W}
    {a a' : Control V} {b b' : Control W}
    (ha : PairBudget G B a a') (hb : PairBudget H B b b') :
    PairBudget (G.sum H) B (join a b) (join a' b') := by
  rw [pairBudget_iff] at ha hb ⊢
  rintro (v|v)
  · simpa [Finset.sum_filter, Fintype.sum_sum_type, join] using ha v
  · simpa [Finset.sum_filter, Fintype.sum_sum_type, join] using hb v

#print axioms record_tensor
#print axioms overlap_tensor
#print axioms pairBudget_join
end
end RelationalCompatibility.Sector
