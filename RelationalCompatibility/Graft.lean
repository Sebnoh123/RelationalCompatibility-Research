import RelationalCompatibility.Partition
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Join two disjoint finite rooted graphs by a single bridge. The conditional
sums below are evaluations of the existing subset polynomial, not a second model. -/
namespace RelationalCompatibility
namespace TreeWitness
open Classical PhaseGraph
noncomputable section

structure Rooted where
  V : Type
  [finiteVertices : Fintype V]
  root : V
  net : PhaseGraph V
  activity : V → ℂ
  isTree : net.graph.IsTree

attribute [instance] Rooted.finiteVertices

def rest (T : Rooted) : Finset T.V := Finset.univ.erase T.root
def D (T : Rooted) := T.net.partition (rest T) T.activity
def U (T : Rooted) := T.activity T.root *
  T.net.partition (rest T) (T.net.shift T.root T.activity)
def load (T : Rooted) (v : T.V) := ∑ u, |T.net.edgeAngle s(v,u)|

theorem partition_eq (T : Rooted) : T.net.partition Finset.univ T.activity = D T + U T :=
  T.net.partition_delete (Finset.mem_univ _) _

private def joined (P Q : Rooted) (t : ℝ) : PhaseGraph (P.V ⊕ Q.V) where
  graph := P.net.graph.sum Q.net.graph ⊔ SimpleGraph.edge (.inl P.root) (.inr Q.root)
  angle := Sym2.lift ⟨fun a b => match a,b with
    | .inl u, .inl v => P.net.angle s(u,v)
    | .inr u, .inr v => Q.net.angle s(u,v)
    | _, _ => t, by rintro (a|a) (b|b) <;> simp [Sym2.eq_swap]⟩

private theorem joined_tree (P Q : Rooted) (t : ℝ) : (joined P Q t).graph.IsTree := by
  let G := P.net.graph
  let H := Q.net.graph
  have conn : (joined P Q t).graph.Connected := P.isTree.isConnected.sum_sup_edge Q.isTree.isConnected
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨conn, le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one⟩
  have split : G.sum H = G.map Function.Embedding.inl ⊔ H.map Function.Embedding.inr := by
    ext (u|u) (v|v) <;> simp [SimpleGraph.map_adj]
  have hc : (G.sum H).edgeSet.ncard ≤ G.edgeSet.ncard + H.edgeSet.ncard := by
    rw [split, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_map, SimpleGraph.edgeSet_map]
    exact (Set.ncard_union_le ..).trans (add_le_add (Set.ncard_image_le) (Set.ncard_image_le))
  have hp := (SimpleGraph.isTree_iff_connected_and_card.mp P.isTree).2
  have hq := (SimpleGraph.isTree_iff_connected_and_card.mp Q.isTree).2
  change ((G.sum H) ⊔ SimpleGraph.edge (.inl P.root) (.inr Q.root)).edgeSet.ncard + 1 ≤ Nat.card (P.V ⊕ Q.V)
  rw [SimpleGraph.edgeSet_sup, SimpleGraph.edge_edgeSet_of_ne (by simp), Nat.card_sum]
  have hadd := Set.ncard_union_le (G.sum H).edgeSet {s(Sum.inl P.root,Sum.inr Q.root)}
  rw [Set.ncard_singleton] at hadd
  change G.edgeSet.ncard + 1 = _ at hp
  change H.edgeSet.ncard + 1 = _ at hq
  omega

def graft (P Q : Rooted) (t : ℝ) : Rooted where
  V := P.V ⊕ Q.V
  root := .inl P.root
  net := joined P Q t
  activity := Sum.elim P.activity Q.activity
  isTree := joined_tree P Q t

private theorem angle_ll (P Q : Rooted) (t : ℝ) (u v : P.V) :
    (joined P Q t).edgeAngle s(.inl u,.inl v) = P.net.edgeAngle s(u,v) := by
  simp [joined, edgeAngle, SimpleGraph.mem_edgeSet, SimpleGraph.edge_adj]

private theorem angle_rr (P Q : Rooted) (t : ℝ) (u v : Q.V) :
    (joined P Q t).edgeAngle s(.inr u,.inr v) = Q.net.edgeAngle s(u,v) := by
  simp [joined, edgeAngle, SimpleGraph.mem_edgeSet, SimpleGraph.edge_adj]

private theorem angle_lr (P Q : Rooted) (t : ℝ) (u : P.V) (v : Q.V) :
    (joined P Q t).edgeAngle s(.inl u,.inr v) =
      if u = P.root ∧ v = Q.root then t else 0 := by
  simp [joined, edgeAngle, SimpleGraph.mem_edgeSet, SimpleGraph.edge_adj]

private theorem angle_rl (P Q : Rooted) (t : ℝ) (u : Q.V) (v : P.V) :
    (joined P Q t).edgeAngle s(.inr u,.inl v) =
      if u = Q.root ∧ v = P.root then t else 0 := by
  rw [Sym2.eq_swap, angle_lr]; simp only [and_comm]

theorem load_graft_left (P Q : Rooted) (t : ℝ) (u : P.V) :
    load (graft P Q t) (.inl u) = load P u + if u = P.root then |t| else 0 := by
  change (∑ v : P.V ⊕ Q.V, |(joined P Q t).edgeAngle s(.inl u,v)|) = _
  rw [Fintype.sum_sum_type]
  by_cases hu : u = P.root <;> simp [angle_ll, angle_lr, hu, load, apply_ite abs]

theorem load_graft_right (P Q : Rooted) (t : ℝ) (u : Q.V) :
    load (graft P Q t) (.inr u) = load Q u + if u = Q.root then |t| else 0 := by
  change (∑ v : P.V ⊕ Q.V, |(joined P Q t).edgeAngle s(.inr u,v)|) = _
  rw [Fintype.sum_sum_type]
  by_cases hu : u = Q.root <;> simp [angle_rr, angle_rl, hu, load, apply_ite abs, add_comm]

/-- Every actual edge angle lies in the same interval; nonedges are zero. -/
def Capped (P : Rooted) (cap : ℝ) := ∀ u v, P.net.edgeAngle s(u,v) ∈ Set.Icc 0 cap

theorem capped_graft {P Q : Rooted} {cap t : ℝ} (hp : Capped P cap) (hq : Capped Q cap)
    (ht : t ∈ Set.Icc 0 cap) : Capped (graft P Q t) cap := by
  intro u v
  change (joined P Q t).edgeAngle s(u,v) ∈ _
  cases u <;> cases v
  · rw [angle_ll]; apply hp
  · rw [angle_lr]; split <;> first | exact ht | exact ⟨le_rfl, ht.1.trans ht.2⟩
  · rw [angle_rl]; split <;> first | exact ht | exact ⟨le_rfl, ht.1.trans ht.2⟩
  · rw [angle_rr]; apply hq

private theorem part_insert {V : Type} [DecidableEq V] (G : PhaseGraph V) (z : V → ℂ) {u : V}
    {s : Finset V} (hu : u ∉ s) : G.partition (insert u s) z =
      G.partition s z + z u * G.partition s (G.shift u z) := by
  simpa [hu] using G.partition_delete (Finset.mem_insert_self u s) z

private theorem part_map {V W : Type} (G : PhaseGraph V) (H : PhaseGraph W) (f : V ↪ W)
    (he : ∀ u v, H.edgeAngle s(f u,f v) = G.edgeAngle s(u,v)) (s : Finset V) (z : W → ℂ) :
    H.partition (s.map f) z = G.partition s (z ∘ f) := by
  induction s using Finset.induction_on generalizing z with
  | empty => simp
  | @insert u s hu ih =>
    rw [Finset.map_insert, part_insert _ _ (by simpa using hu), part_insert _ _ hu, ih, ih]
    have hs : H.shift (f u) z ∘ f = G.shift u (z ∘ f) := by funext v; simp [shift, he]
    rw [hs]; rfl

private theorem separated (P Q : Rooted) (t : ℝ) (s : Finset P.V) (b : Finset Q.V)
    (ha : P.root ∉ s) (z : P.V ⊕ Q.V → ℂ) :
    (joined P Q t).partition (s.disjSum b) z =
      P.net.partition s (z ∘ Sum.inl) * Q.net.partition b (z ∘ Sum.inr) := by
  induction s using Finset.induction_on generalizing z with
  | empty =>
    simpa using part_map Q.net (joined P Q t) Function.Embedding.inr (angle_rr P Q t) b z
  | @insert u s hu ih =>
    have ha' : P.root ∉ s := fun h => ha (Finset.mem_insert_of_mem h)
    have hne : u ≠ P.root := fun h => ha (h ▸ Finset.mem_insert_self u s)
    have hi : (insert u s).disjSum b = insert (Sum.inl u) (s.disjSum b) := by
      ext (v|v) <;> simp
    have hl : (joined P Q t).shift (.inl u) z ∘ Sum.inl = P.net.shift u (z ∘ Sum.inl) := by
      funext v; simp [shift, angle_ll]
    have hr : (joined P Q t).shift (.inl u) z ∘ Sum.inr = z ∘ Sum.inr := by
      funext v; simp [shift, angle_lr, hne, phase]
    rw [hi, part_insert (joined P Q t) z (u := Sum.inl u) (s := s.disjSum b) (by simpa using hu),
      part_insert P.net _ hu, ih ha', ih ha', hl, hr]
    simp only [Function.comp_apply]; ring

private theorem without_root (P Q : Rooted) (t : ℝ) :
    rest (graft P Q t) = (rest P).disjSum (Finset.univ : Finset Q.V) := by
  ext (v|v) <;> simp [rest, graft]

theorem D_graft (P Q : Rooted) (t : ℝ) : D (graft P Q t) = D P * (D Q + U Q) := by
  change (joined P Q t).partition (rest (graft P Q t)) _ = _
  rw [without_root, separated _ _ _ _ _ (show P.root ∉ rest P by simp [rest]),
    ← partition_eq Q]
  rfl

theorem U_graft (P Q : Rooted) (t : ℝ) :
    U (graft P Q t) = U P * (D Q + phase t * U Q) := by
  let z := Sum.elim P.activity Q.activity
  let z' := (joined P Q t).shift (.inl P.root) z
  have hl : z' ∘ Sum.inl = P.net.shift P.root P.activity := by
    funext u; simp [z', z, shift, angle_ll]
  have hr : z' ∘ Sum.inr = Function.update Q.activity Q.root (phase t * Q.activity Q.root) := by
    funext u; by_cases h : u = Q.root
    · subst u; simp [z', z, shift, angle_lr]
    · simp [z', z, shift, angle_lr, h, phase]
  change P.activity P.root * (joined P Q t).partition (rest (graft P Q t)) z' = _
  rw [without_root, separated _ _ _ _ _ (show P.root ∉ rest P by simp [rest]), hl, hr,
    Q.net.partition_modify (Finset.mem_univ Q.root)]
  unfold U D rest; ring

#print axioms partition_eq
#print axioms joined_tree
#print axioms load_graft_left
#print axioms load_graft_right
#print axioms capped_graft
#print axioms separated
#print axioms D_graft
#print axioms U_graft

end
end TreeWitness
end RelationalCompatibility
