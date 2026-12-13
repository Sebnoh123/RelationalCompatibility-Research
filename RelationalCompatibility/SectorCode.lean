import RelationalCompatibility.SectorTensor
import RelationalCompatibility.TreeRealization

/-! Finite binary-sector, graph-controlled codes. There is a reference
codeword; the budget is imposed on every ordered pair, not just the reference. -/
namespace RelationalCompatibility.Sector
open Classical PhaseGraph
noncomputable section

structure Book (g B : ℝ) where
  V : Type
  I : Type
  [vertices : Fintype V]
  [labels : Fintype I]
  graph : SimpleGraph V
  word : I → Control V
  base : I
  anchored : word base = reference V
  budget : ∀ i j, PairBudget graph B (word i) (word j)
  orthogonal : ∀ i j, i ≠ j → overlap graph g (word i) (word j) = 0

attribute [instance] Book.vertices Book.labels

private theorem pair_self {V : Type} [Fintype V] (G : SimpleGraph V) (a : Control V)
    {B : ℝ} (hB : 0 ≤ B) : PairBudget G B a a := by
  rw [pairBudget_iff]; simp [hB]

private theorem pair_rev {V : Type} [Fintype V] {G : SimpleGraph V} {a b : Control V}
    {B : ℝ} (h : PairBudget G B a b) : PairBudget G B b a := by
  rw [pairBudget_iff] at h ⊢
  simpa only [abs_sub_comm (a.edge _) (b.edge _)] using h

def trivialBook (g : ℝ) {B : ℝ} (hB : 0 ≤ B) (n : ℕ) : Book g B where
  V := Fin n
  I := Unit
  graph := ⊥
  word := fun _ => reference _
  base := ()
  anchored := rfl
  budget := fun _ _ => pair_self _ _ hB
  orthogonal := fun i j h => (h (Subsingleton.elim i j)).elim

def productBook {g B : ℝ} (hg : g ∈ Set.Icc 0 1) (A C : Book g B) : Book g B where
  V := A.V ⊕ C.V
  I := A.I × C.I
  graph := A.graph.sum C.graph
  word i := join (A.word i.1) (C.word i.2)
  base := (A.base,C.base)
  anchored := by rw [A.anchored, C.anchored, join_reference]
  budget := fun i j => pairBudget_join (A.budget i.1 j.1) (C.budget i.2 j.2)
  orthogonal := by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    rw [overlap_tensor hg]
    by_cases hij : i = j
    · have hkl : k ≠ l := fun e => h (Prod.ext hij e)
      simp [C.orthogonal k l hkl]
    · simp [A.orthogonal i j hij]

/-- Convert any successful R49 witness to an anchored physical two-record code
on its very same graph. In the reverse direction the signed resource is negated. -/
def binaryBook {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (hB : 0 ≤ B) (T : TreeWitness.Rooted)
    (α : T.V → ℝ) (ha : ∀ v, T.activity v = (((1-g)/g : ℝ):ℂ) * phase (α v))
    (hb : T.net.WithinBudget Finset.univ B) (hzero : T.net.partition Finset.univ T.activity = 0) :
    Book g B := by
  let on : Control T.V := ⟨α,T.net.angle⟩
  let off := reference T.V
  have hr : relative off on = on := by simp [off,relative,reference,on]
  have hn : network T.net.graph on = T.net := rfl
  have hp : PairBudget T.net.graph B off on := by simpa [PairBudget,hr,hn] using hb
  have ho : overlap T.net.graph g off on = 0 := by
    apply (orthogonal_iff hg hg' _ _ _).mpr
    rw [hr, hn]
    have he : activity g on = T.activity := funext fun v => (ha v).symm
    rwa [he]
  refine { V := T.V, I := Bool, graph := T.net.graph, base := false,
           word := fun b => if b then on else off, anchored := rfl,
           budget := ?_, orthogonal := ?_ }
  · intro i j
    cases i <;> cases j <;> first | exact hp | exact pair_rev hp | exact pair_self _ _ hB
  · intro i j h
    cases i <;> cases j <;> first | exact (h rfl).elim | exact ho | exact inner_eq_zero_symm.mp ho

def copies {g B : ℝ} (hg : g ∈ Set.Icc 0 1) (hB : 0 ≤ B) (A : Book g B) : ℕ → Book g B
  | 0 => trivialBook g hB 0
  | b+1 => productBook hg (copies hg hB A b) A

theorem copies_card {g B : ℝ} (hg : g ∈ Set.Icc 0 1) (hB : 0 ≤ B) (A : Book g B) (b : ℕ) :
    Fintype.card (copies hg hB A b).V = b * Fintype.card A.V ∧
      Fintype.card (copies hg hB A b).I = Fintype.card A.I ^ b := by
  induction b with
  | zero => simp [copies,trivialBook]
  | succ b ih =>
    change Fintype.card ((copies hg hB A b).V ⊕ A.V) = _ ∧ Fintype.card ((copies hg hB A b).I × A.I) = _
    simp [Fintype.card_sum, Fintype.card_prod, ih.1, ih.2, Nat.succ_mul, pow_succ]

/-- Selecting fewer labels loses neither the reference word nor the relative budget. -/
def restrictBook {g B : ℝ} (A : Book g B) (M : ℕ) (hM : 0 < M) (h : M ≤ Fintype.card A.I) :
    Book g B := by
  let e : Fin M ↪ A.I := (Function.Embedding.nonempty_of_card_le (by simpa using h)).some
  let base : Fin M := ⟨0,hM⟩
  let f := e.trans (Equiv.swap (e base) A.base).toEmbedding
  exact { V := A.V, I := Fin M, graph := A.graph, word := fun i => A.word (f i), base := base,
          anchored := by simpa [f] using A.anchored,
          budget := fun i j => A.budget _ _,
          orthogonal := fun i j hn => A.orthogonal _ _ (f.injective.ne hn) }

theorem ground_bound {g B : ℝ} (hg : g ∈ Set.Icc 0 1) (A : Book g B) :
    (Fintype.card A.I : ℝ) * g^(Fintype.card A.V) ≤ 1 := by
  let ψ := fun i => record A.graph g (A.word i)
  have orth : Orthonormal ℂ ψ := orthonormal_iff_ite.mpr (by
    intro i j
    by_cases e : i = j
    · subst j; simpa [ψ,record] using state_normalized hg (energy A.graph (A.word i))
    · simpa [e] using A.orthogonal i j e)
  let e₀ : Joint (Finset A.V) := EuclideanSpace.single (∅,∅) 1
  have coeff (i : A.I) : ‖inner ℂ (ψ i) e₀‖^2 = g^(Fintype.card A.V) := by
    change ‖inner ℂ (ψ i) (EuclideanSpace.single (∅,∅) 1)‖^2 = _
    rw [EuclideanSpace.inner_single_right]
    simp [ψ, record, state, amplitude, weight, energy, phase,
      Real.norm_eq_abs, Real.sq_sqrt (pow_nonneg hg.1 _)]
  simpa using groundWeight_bound Finset.univ orth (ground:=e₀)
    (by simp [e₀]) (fun i _ => coeff i)

theorem finite_lower {g B : ℝ} (hg : g ∈ Set.Icc 0 1) (hB : 0 ≤ B) (bit : Book g B)
    (hbit : Fintype.card bit.I = 2) (N : ℕ) :
    ∃ C : Book g B, Fintype.card C.V = N ∧ Fintype.card C.I = 2^(N/Fintype.card bit.V) := by
  let b := N / Fintype.card bit.V
  let used := copies hg hB bit b
  let pad := trivialBook g hB (N - b * Fintype.card bit.V)
  obtain ⟨hv,hi⟩ := copies_card hg hB bit b
  refine ⟨productBook hg used pad, ?_, ?_⟩
  · change Fintype.card (used.V ⊕ Fin _) = _
    simp only [Fintype.card_sum, Fintype.card_fin, used, hv]
    have h := Nat.div_mul_le_self N (Fintype.card bit.V)
    dsimp [b]; omega
  · change Fintype.card (used.I × Unit) = _
    simp [used, hi, hbit, b]

theorem accessible_iff {g B : ℝ} (hg : 1/2 < g) (hg' : g < 1) {M : ℕ} (hM : 2 ≤ M) :
    (∃ C : Book g B, Fintype.card C.I = M) ↔ criticalBudget (-Real.log ((1-g)/g)) < B := by
  have hg₀ : 0 < g := by linarith
  constructor
  · rintro ⟨C,hcard⟩
    have hn : Nontrivial C.I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i,j,hij⟩ := exists_pair_ne C.I
    by_contra! h
    exact forbidden_pair hg hg' h _ _ _ (C.budget i j) (C.orthogonal i j hij)
  · intro h
    obtain ⟨T,α,ha,_,hb,hz⟩ := (TreeWitness.r49_exact hg hg').2 h
    have hB : 0 ≤ B := le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hb T.root (Finset.mem_univ _))
    let bit := binaryBook hg₀ hg'.le hB T α ha hb hz
    have hbit : Fintype.card bit.I = 2 := rfl
    let C := copies ⟨hg₀.le,hg'.le⟩ hB bit M
    have hlarge : M ≤ Fintype.card C.I := by
      change M ≤ Fintype.card (copies _ _ _ M).I
      rw [(copies_card _ _ _ _).2, hbit]; exact Nat.lt_two_pow_self.le
    exact ⟨restrictBook C M (by omega) hlarge, Fintype.card_fin _⟩

#print axioms binaryBook
#print axioms copies_card
#print axioms ground_bound
#print axioms finite_lower
#print axioms accessible_iff
end
end RelationalCompatibility.Sector
