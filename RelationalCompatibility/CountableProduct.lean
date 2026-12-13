import RelationalCompatibility.CountableSchmidt
import RelationalCompatibility.SectorCapacity
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin

/-! R52: actual independent product laws. All finite products of arbitrary
summable nonnegative laws are taken on the full configuration index type,
not a binary truncation. No Gibbs spectral capacity theorem is assumed. -/

namespace RelationalCompatibility.CountableSchmidt
open Classical
noncomputable section

variable {I V : Type*}

private theorem hasSum_pair_nonneg {A C : Type*} (f : A → ℝ) (g : C → ℝ)
    (a c : ℝ) (hf : HasSum f a) (hg : HasSum g c)
    (hf₀ : ∀ i, 0 ≤ f i) (hg₀ : ∀ j, 0 ≤ g j) :
    HasSum (fun x : A × C => f x.1 * g x.2) (a*c) :=
  HasSum.mul hf hg (Summable.mul_of_nonneg hf.summable hg.summable hf₀ hg₀)

/-- Finite product of nonnegative series; no summability assumption on the
joint series is needed. The two-factor comparison theorem supplies it. -/
theorem hasSum_fin_product (n : ℕ) (p : Fin n → I → ℝ) (m : Fin n → ℝ)
    (hp : ∀ v i, 0 ≤ p v i) (hs : ∀ v, HasSum (p v) (m v)) :
    HasSum (fun a : Fin n → I => ∏ v, p v (a v)) (∏ v, m v) := by
  induction n with
  | zero =>
    simpa using (hasSum_unique (fun _ : Fin 0 → I => (1 : ℝ)))
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => I)
    have ht := ih (fun v => p v.succ) (fun v => m v.succ)
      (fun v i => hp v.succ i) (fun v => hs v.succ)
    have hn : ∀ a : Fin n → I, 0 ≤ ∏ v, p v.succ (a v) :=
      fun a => Finset.prod_nonneg fun v _ => hp v.succ (a v)
    let f : (Fin n → I) → ℝ := fun a => ∏ v : Fin n, p v.succ (a v)
    let c : ℝ := ∏ v : Fin n, m v.succ
    have htail : HasSum f c := ht
    have hprod := hasSum_pair_nonneg (p 0) f (m 0) c (hs 0) htail (hp 0) hn
    apply e.hasSum_iff.mp
    simpa [Function.comp_def, e, Fin.consEquiv, Fin.prod_univ_succ, f, c] using hprod

theorem hasSum_fintype_product [Fintype V] (p : V → I → ℝ) (m : V → ℝ)
    (hp : ∀ v i, 0 ≤ p v i) (hs : ∀ v, HasSum (p v) (m v)) :
    HasSum (fun a : V → I => ∏ v, p v (a v)) (∏ v, m v) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let E : (Fin (Fintype.card V) → I) ≃ (V → I) := Equiv.arrowCongr e (Equiv.refl I)
  have h := hasSum_fin_product (Fintype.card V) (fun i => p (e i))
    (fun i => m (e i)) (fun v i => hp (e v) i) (fun v => hs (e v))
  apply E.hasSum_iff.mp
  rw [← e.prod_comp m]
  convert h using 1
  funext a
  change (∏ v, p v (a (e.symm v))) = ∏ i, p (e i) (a i)
  apply Fintype.prod_equiv e.symm
  intro v
  rw [e.apply_symm_apply]

variable [Fintype V]

/-- Independent finite collection of identically distributed blocks. -/
def productLaw (p : I → ℝ) (a : V → I) : ℝ := ∏ v, p (a v)

theorem productLaw_nonneg (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (a : V → I) :
    0 ≤ productLaw p a := Finset.prod_nonneg fun v _ => hp (a v)

theorem productLaw_hasSum (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) :
    HasSum (productLaw (V:=V) p) 1 := by
  simpa [productLaw] using hasSum_fintype_product (V:=V) (fun _ => p)
    (fun _ => (1 : ℝ)) (fun _ => hp) (fun _ => hs)

/-- Record every excited block, including all of its non-ground levels. -/
def excited (ground : I) (a : V → I) : Finset V :=
  Finset.univ.filter fun v => a v ≠ ground

private def localMask (p : I → ℝ) (ground : I) (s : Finset V) (v : V) (i : I) : ℝ :=
  if v ∈ s then (if i ≠ ground then p i else 0) else (if i = ground then p i else 0)

private theorem localMask_nonneg (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ground : I) (s : Finset V) (v : V) (i : I) :
    0 ≤ localMask p ground s v i := by
  unfold localMask
  split <;> split <;> simp [hp]

private theorem localMask_hasSum (p : I → ℝ) (hs : HasSum p 1)
    (ground : I) (s : Finset V) (v : V) :
    HasSum (localMask p ground s v) (if v ∈ s then 1 - p ground else p ground) := by
  have hground : HasSum (fun i => if i = ground then p i else 0) (p ground) := by
    have h : HasSum (fun i => if i = ground then p i else 0)
        ((fun i => if i = ground then p i else 0) ground) := by
      apply hasSum_single ground
      intro i hi
      simp [hi]
    simpa using h
  by_cases hv : v ∈ s
  · rw [if_pos hv]
    have he : localMask p ground s v =
        p - (fun i => if i = ground then p i else 0) := by
      funext i
      by_cases hi : i = ground <;> simp [localMask, hv, hi]
    rw [he]
    exact hs.sub hground
  · rw [if_neg hv]
    have he : localMask p ground s v = (fun i => if i = ground then p i else 0) := by
      funext i
      simp [localMask, hv]
    rw [he]
    exact hground

private theorem product_mask (p : I → ℝ) (ground : I) (s : Finset V)
    (a : V → I) :
    (∏ v, localMask p ground s v (a v)) =
      if excited ground a = s then productLaw p a else 0 := by
  by_cases h : excited ground a = s
  · rw [if_pos h]
    unfold productLaw
    apply Finset.prod_congr rfl
    intro v _
    have hv : a v ≠ ground ↔ v ∈ s := by rw [← h]; simp [excited]
    by_cases hm : v ∈ s
    · simp [localMask, hm, hv.mpr hm]
    · have hnot : ¬ a v ≠ ground := fun he => hm (hv.mp he)
      simp [localMask, hm, not_not.mp hnot]
  · rw [if_neg h]
    have hex : ∃ v : V, ¬ ((a v ≠ ground) ↔ v ∈ s) := by
      by_contra! h'
      apply h
      ext v
      simpa [excited] using h' v
    obtain ⟨v,hv⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    by_cases hm : v ∈ s <;> by_cases he : a v = ground <;>
      simp_all [localMask]

private theorem sector_product (g : ℝ) (s : Finset V) :
    (∏ v, if v ∈ s then 1-g else g) = Sector.weight g s := by
  calc
    _ = (∏ v ∈ s, (1-g)) * ∏ v ∈ sᶜ, g := by
      rw [← Finset.prod_mul_prod_compl s (fun v => if v ∈ s then 1-g else g)]
      congr 1
      · apply Finset.prod_congr rfl
        intro v hv
        simp [hv]
      · apply Finset.prod_congr rfl
        intro v hv
        simp [Finset.mem_compl.mp hv]
    _ = _ := by simp [Sector.weight, Finset.card_compl]

/-- Exact Bernoulli fibre mass of the full independent product law.
The summability proof above includes all the countably many configurations. -/
theorem product_fibre (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1)
    (ground : I) (s : Finset V) :
    (∑' a : {a : V → I // excited ground a = s}, productLaw p a.val) =
      Sector.weight (p ground) s := by
  have hm := hasSum_fintype_product (localMask p ground s)
    (fun v => if v ∈ s then 1-p ground else p ground)
    (localMask_nonneg p hp ground s) (localMask_hasSum p hs ground s)
  simp_rw [product_mask] at hm
  rw [sector_product] at hm
  let e : {a : V → I // excited ground a = s} → (V → I) := Subtype.val
  have he : Function.Injective e := Subtype.val_injective
  have hoff : ∀ a ∉ Set.range e,
      (if excited ground a = s then productLaw p a else 0) = 0 := by
    intro a ha
    have hn : excited ground a ≠ s := fun h => ha ⟨⟨a,h⟩,rfl⟩
    simp [hn]
  have hh := (he.hasSum_iff hoff).mpr hm
  have hsum : HasSum (fun a : {a : V → I // excited ground a = s} =>
      productLaw p a.val) (Sector.weight (p ground) s) := by
    convert hh using 1
    funext a
    simp [Function.comp_def, e, a.property]
  exact hsum.tsum_eq

/-- The state for a graph control on the complete independent product
configuration law, rather than a coarse-grained Hilbert space. -/
def productRecord (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1)
    (ground : I) (G : SimpleGraph V) (a : Sector.Control V) : Joint (V → I) :=
  state (productLaw p) (fun x => Sector.energy G a (excited ground x))
    (productLaw_nonneg p hp) (productLaw_hasSum p hp hs).summable

theorem product_overlap (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1)
    (ground : I) (hg : p ground ∈ Set.Icc 0 1)
    (G : SimpleGraph V) (a b : Sector.Control V) :
    inner ℂ (productRecord p hp hs ground G a) (productRecord p hp hs ground G b) =
      Sector.overlap G (p ground) a b := by
  exact overlap_lift G (p ground) hg (productLaw p) (productLaw_nonneg p hp)
    (productLaw_hasSum p hp hs).summable (excited ground)
    (product_fibre p hp hs ground) a b

theorem product_marginals (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1)
    (ground : I) (G : SimpleGraph V) (a : Sector.Control V) (x y : V → I) :
    marginalA (productRecord p hp hs ground G a) x y =
      (if x = y then (productLaw p x : ℂ) else 0) ∧
    marginalB (productRecord p hp hs ground G a) x y =
      (if x = y then (productLaw p x : ℂ) else 0) := by
  have h := both_marginals (productLaw p)
    (fun z => Sector.energy G a (excited ground z)) (productLaw_nonneg p hp)
    (productLaw_hasSum p hp hs).summable x y
  by_cases e : x = y <;> simpa [productRecord, e] using h

/-- Every checked finite code lifts to actual full-spectrum joint states.
The graph, label set and pairwise budgets are literally the same. -/
theorem book_lift {B : ℝ} (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1)
    (ground : I) (hg : p ground ∈ Set.Icc 0 1) (A : Sector.Book (p ground) B) :
    Orthonormal ℂ (fun i : A.I => productRecord p hp hs ground A.graph (A.word i)) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [product_overlap p hp hs ground hg]
  by_cases e : i = j
  · subst j
    rw [if_pos rfl]
    exact Sector.state_normalized hg (Sector.energy A.graph (A.word i))
  · rw [if_neg e]
    exact A.orthogonal i j e

/-- No additional interaction resource is introduced by this lift.
Here we assert existence of a code with the actual Hilbert-space states;
all controls and their pairwise budgets are carried by the verified Book. -/
theorem accessible_full_product {B : ℝ} {M : ℕ} (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : HasSum p 1) (ground : I) (hg : 1/2 < p ground) (hg' : p ground < 1)
    (hM : 2 ≤ M) :
    (∃ A : Sector.Book (p ground) B, Fintype.card A.I = M ∧
      Orthonormal ℂ (fun i : A.I => productRecord p hp hs ground A.graph (A.word i))) ↔
      criticalBudget (-Real.log ((1-p ground)/p ground)) < B := by
  constructor
  · rintro ⟨A,hcard,_⟩
    exact (Sector.accessible_iff hg hg' hM).mp ⟨A,hcard⟩
  · intro h
    obtain ⟨A,hcard⟩ := (Sector.accessible_iff hg hg' hM).mpr h
    have hg₀ : 0 ≤ p ground := hp ground
    exact ⟨A,hcard,book_lift p hp hs ground ⟨hg₀,hg'.le⟩ A⟩

#print axioms hasSum_fin_product
#print axioms hasSum_fintype_product
#print axioms product_fibre
#print axioms product_overlap
#print axioms product_marginals
#print axioms book_lift
#print axioms accessible_full_product

end
end RelationalCompatibility.CountableSchmidt
