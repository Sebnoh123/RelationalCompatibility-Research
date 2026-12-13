import RelationalCompatibility.DegreeObstruction

/-! Quantify the actual vertex count and degree of the R49 built tree.
This is a structural witness lemma, independent of asymptotic estimates. -/
namespace RelationalCompatibility.TreeWitness
open Classical PhaseGraph DegreeObstruction
noncomputable section

def degree (T : Rooted) (v : T.V) : ℕ :=
  ∑ u : T.V, if T.net.graph.Adj v u then 1 else 0

theorem degree_eq_card (T : Rooted) (v : T.V) :
    degree T v = (Finset.univ.filter (T.net.graph.Adj v)).card := by
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  rfl

theorem degree_leaf (a : ℂ) (v : (leaf a).V) : degree (leaf a) v = 0 := by
  simp [degree,leaf]

theorem degree_graft_left (P Q : Rooted) (t : ℝ) (u : P.V) :
    degree (graft P Q t) (.inl u) = degree P u + if u=P.root then 1 else 0 := by
  have hll (v : P.V) : (graft P Q t).net.graph.Adj (.inl u) (.inl v) ↔ P.net.graph.Adj u v := by
    change ((P.net.graph.sum Q.net.graph) ⊔ SimpleGraph.edge (.inl P.root) (.inr Q.root)).Adj (.inl u) (.inl v) ↔ _
    simp [SimpleGraph.edge_adj]
  have hlr (v : Q.V) : (graft P Q t).net.graph.Adj (.inl u) (.inr v) ↔ u=P.root ∧ v=Q.root := by
    change ((P.net.graph.sum Q.net.graph) ⊔ SimpleGraph.edge (.inl P.root) (.inr Q.root)).Adj (.inl u) (.inr v) ↔ _
    simp [SimpleGraph.edge_adj]
  unfold degree
  have hsum (f : (graft P Q t).V → ℕ) :
      (∑ v, f v) = (∑ v : P.V, f (.inl v)) + ∑ v : Q.V, f (.inr v) := by
    change (∑ v : P.V ⊕ Q.V, f v) = _
    exact Fintype.sum_sum_type f
  rw [hsum]
  simp only [hll,hlr]
  by_cases hu : u=P.root <;> simp [hu]

theorem degree_graft_right (P Q : Rooted) (t : ℝ) (u : Q.V) :
    degree (graft P Q t) (.inr u) = degree Q u + if u=Q.root then 1 else 0 := by
  have hrr (v : Q.V) : (graft P Q t).net.graph.Adj (.inr u) (.inr v) ↔ Q.net.graph.Adj u v := by
    change ((P.net.graph.sum Q.net.graph) ⊔ SimpleGraph.edge (.inl P.root) (.inr Q.root)).Adj (.inr u) (.inr v) ↔ _
    simp [SimpleGraph.edge_adj]
  have hrl (v : P.V) : (graft P Q t).net.graph.Adj (.inr u) (.inl v) ↔ u=Q.root ∧ v=P.root := by
    change ((P.net.graph.sum Q.net.graph) ⊔ SimpleGraph.edge (.inl P.root) (.inr Q.root)).Adj (.inr u) (.inl v) ↔ _
    simp [SimpleGraph.edge_adj,and_comm]
  unfold degree
  have hsum (f : (graft P Q t).V → ℕ) :
      (∑ v, f v) = (∑ v : P.V, f (.inl v)) + ∑ v : Q.V, f (.inr v) := by
    change (∑ v : P.V ⊕ Q.V, f v) = _
    exact Fintype.sum_sum_type f
  rw [hsum]
  simp only [hrr,hrl]
  by_cases hu : u=Q.root <;> simp [hu,add_comm]

theorem layer_card (C : Rooted) (θ : ℝ) (a : ℂ) (k : ℕ) :
    Fintype.card (layer C θ a k).V = 1+k*Fintype.card C.V := by
  induction k with
  | zero => simp [layer,leaf]
  | succ k ih =>
    change Fintype.card ((layer C θ a k).V ⊕ C.V) = _
    rw [Fintype.card_sum,ih,Nat.succ_mul]
    omega

theorem layer_degree (C : Rooted) (θ : ℝ) (a : ℂ) (k d : ℕ)
    (hC : ∀ v, degree C v ≤ d+1) (hr : degree C C.root ≤ d)
    (hk : k≤d) :
    (∀ v, degree (layer C θ a k) v ≤ d+1) ∧
      degree (layer C θ a k) (layer C θ a k).root = k := by
  induction k with
  | zero => simp [layer,degree_leaf]
  | succ k ih =>
    obtain ⟨hb,hroot⟩ := ih (by omega)
    refine ⟨?_,?_⟩
    · intro v
      change degree (graft (layer C θ a k) C θ) v ≤ d+1
      rcases v with v|v
      · rw [degree_graft_left]
        by_cases h : v=(layer C θ a k).root
        · rw [if_pos h,h,hroot]; omega
        · rw [if_neg h,Nat.add_zero]; exact hb v
      · rw [degree_graft_right]
        by_cases h : v=C.root
        · rw [if_pos h,h]; omega
        · rw [if_neg h,Nat.add_zero]; exact hC v
    · change degree (graft (layer C θ a k) C θ) (.inl (layer C θ a k).root) = _
      rw [degree_graft_left,if_pos rfl,hroot]

def order (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 1+d*order d n

theorem built_size_degree {d n : ℕ} {T : Rooted} (h : Built d n T) :
    Fintype.card T.V = order d n ∧
      (∀ v, degree T v ≤ d+1) ∧ degree T T.root ≤ d := by
  induction h with
  | base a =>
    refine ⟨by simp [leaf,order],fun v => ?_,?_⟩
    · rw [degree_leaf]; omega
    · rw [degree_leaf]; omega
  | @node n C child θ a ih =>
    obtain ⟨hc,hdeg,hroot⟩ := ih
    obtain ⟨hl,hr⟩ := layer_degree C θ a d d hdeg hroot le_rfl
    exact ⟨by rw [layer_card,hc,order],hl,hr.le⟩

theorem built_degreeLE {d n : ℕ} {T : Rooted} (h : Built d n T) :
    DegreeLE T.net Finset.univ (d+1) := by
  intro v _
  rw [← degree_eq_card T v]
  exact (built_size_degree h).2.1 v

theorem order_eq_sum (d n : ℕ) : order d n = ∑ j ∈ Finset.range (n+1), d^j := by
  induction n with
  | zero => simp [order]
  | succ n ih =>
    rw [order,ih,Finset.mul_sum]
    conv_rhs => rw [show n+1+1 = (n+1)+1 by rfl,Finset.sum_range_succ']
    simp only [pow_zero,pow_succ']
    ac_rfl

/-- A supplied uniform decrement gives an exact cancelling finite witness
with known branching, depth and order, not merely an unquantified tree. -/
theorem quantitative_tree {L t δ : ℝ} {d : ℕ}
    (hL : 0<L) (ht : t ∈ Set.Icc 0 Real.pi) (hδ : 0<δ)
    (hstep : ∀ x ∈ Set.Ioc 0 L, Branching.step L d t x ≤ x-δ) :
    ∃ (n : ℕ) (T : Rooted), Built d n T ∧
      Fintype.card T.V = order d n ∧ DegreeLE T.net Finset.univ (d+1) ∧
      (∀ v, ‖T.activity v‖=Real.exp (-L)) ∧
      T.net.WithinBudget Finset.univ (((d:ℝ)+1)*t) ∧
      T.net.partition Finset.univ T.activity=0 := by
  obtain ⟨h,hpos,hcross⟩ := Branching.first_crossing hL hδ hstep
  obtain ⟨θ,hθ,hval⟩ := Branching.tune hL (hpos h le_rfl) ht.1 hcross
  have child := realize_orbit (L:=L) (d:=d) ht h (fun j hj => hpos j hj.le)
  obtain ⟨T,hbuilt,hc,hD,hU⟩ := realize_layer (hpos h le_rfl) hθ ht.2 child (-1)
    (by rw [hval]; simp)
  refine ⟨h+1,T,hbuilt,(built_size_degree hbuilt).1,built_degreeLE hbuilt,
    hc.magnitude,fun v _ => hc.incident v,?_⟩
  rw [partition_eq,hU]; ring

#print axioms built_size_degree
#print axioms order_eq_sum
#print axioms quantitative_tree

end
end RelationalCompatibility.TreeWitness
