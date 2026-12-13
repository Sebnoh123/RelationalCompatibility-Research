import RelationalCompatibility.FourierBins
import RelationalCompatibility.CountableProduct
import RelationalCompatibility.FixedMarginal
import Mathlib.Data.Nat.Pairing

/-! R29/R33: collective capacity from a shift-domination condition.
An explicit coordinatewise monotone enumeration of finite natural tuples
avoids sorting by real energies, tie breaking, and local finiteness of
sublevel sets. Each shifted copy of the full product law lies in the tail.
All claims refer to the untruncated joint Hilbert space. -/

namespace RelationalCompatibility.CollectiveCapacity
open Classical CountableSchmidt
noncomputable section

/-- A bijection of (k+1)-tuples with Nat, monotone in each coordinate. -/
def tupleCode : (k : ℕ) → (Fin (k+1) → ℕ) ≃ ℕ
  | 0 => {
      toFun := fun a => a 0
      invFun := fun n _ => n
      left_inv := fun a => funext fun i => by
        have h : i = 0 := by apply Fin.ext; omega
        subst i
        rfl
      right_inv := fun _ => rfl }
  | k+1 => (Fin.consEquiv (fun _ : Fin (k+2) => ℕ)).symm.trans
      ((Equiv.prodCongr (Equiv.refl ℕ) (tupleCode k)).trans Nat.pairEquiv)

private theorem pair_le_left {a b : ℕ} (c : ℕ) (h : a ≤ b) :
    Nat.pair a c ≤ Nat.pair b c := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact (Nat.pair_lt_pair_left c h).le
  · exact le_rfl

private theorem pair_le_right (a : ℕ) {b c : ℕ} (h : b ≤ c) :
    Nat.pair a b ≤ Nat.pair a c := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact (Nat.pair_lt_pair_right a h).le
  · exact le_rfl

theorem tupleCode_mono (k : ℕ) (a b : Fin (k+1) → ℕ)
    (hab : ∀ i, a i ≤ b i) : tupleCode k a ≤ tupleCode k b := by
  induction k with
  | zero => exact hab 0
  | succ k ih =>
    change Nat.pair (a 0) (tupleCode k (Fin.tail a)) ≤
      Nat.pair (b 0) (tupleCode k (Fin.tail b))
    exact (pair_le_left _ (hab 0)).trans
      (pair_le_right _ (ih (Fin.tail a) (Fin.tail b) (fun i => hab i.succ)))

variable {k : ℕ}

/-- The product distribution allows distinct laws at each coordinate. -/
def jointLaw (p : Fin (k+1) → ℕ → ℝ) (a : Fin (k+1) → ℕ) : ℝ :=
  ∏ v, p v (a v)

def groundMass (p : Fin (k+1) → ℕ → ℝ) : ℝ := jointLaw p (fun _ => 0)

def sequenceLaw (p : Fin (k+1) → ℕ → ℝ) (n : ℕ) : ℝ :=
  jointLaw p ((tupleCode k).symm n)

theorem joint_pos (p : Fin (k+1) → ℕ → ℝ) (hp : ∀ v n, 0 < p v n)
    (a : Fin (k+1) → ℕ) : 0 < jointLaw p a :=
  Finset.prod_pos fun v _ => hp v (a v)

theorem joint_hasSum (p : Fin (k+1) → ℕ → ℝ) (hp : ∀ v n, 0 ≤ p v n)
    (hs : ∀ v, HasSum (p v) 1) : HasSum (jointLaw p) 1 := by
  simpa [jointLaw] using hasSum_fintype_product p (fun _ => (1 : ℝ)) hp hs

theorem sequence_hasSum (p : Fin (k+1) → ℕ → ℝ) (hp : ∀ v n, 0 ≤ p v n)
    (hs : ∀ v, HasSum (p v) 1) : HasSum (sequenceLaw p) 1 := by
  exact ((tupleCode k).symm.hasSum_iff).mpr (joint_hasSum p hp hs)

theorem joint_unique_ground (p : Fin (k+1) → ℕ → ℝ) (hp : ∀ v n, 0 < p v n)
    (hmax : ∀ v n, n ≠ 0 → p v n < p v 0)
    (a : Fin (k+1) → ℕ) (ha : a ≠ fun _ => 0) :
    jointLaw p a < groundMass p := by
  unfold groundMass jointLaw
  apply Finset.prod_lt_prod (fun v _ => hp v (a v))
  · intro v _
    by_cases h : a v = 0
    · simp [h]
    · exact (hmax v (a v) h).le
  · have h : ∃ v, a v ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    obtain ⟨v,hv⟩ := h
    exact ⟨v,Finset.mem_univ _,hmax v _ hv⟩

/-- Pointwise shift domination multiplies across independent modes. -/
theorem joint_shift (p : Fin (k+1) → ℕ → ℝ) (hp : ∀ v n, 0 ≤ p v n)
    (hshift : ∀ v a b, p v a * p v b ≤ p v 0 * p v (a+b))
    (a b : Fin (k+1) → ℕ) :
    jointLaw p a * jointLaw p b ≤ groundMass p * jointLaw p (fun v => a v + b v) := by
  unfold groundMass jointLaw
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun v _ => mul_nonneg (hp v _) (hp v _))
    (fun v _ => hshift v (a v) (b v))

/-- The enumeration's tail contains an injective shifted copy of the full
configuration space. No sorting or asymptotic approximation is used. -/
theorem collective_tail (p : Fin (k+1) → ℕ → ℝ) (hp : ∀ v n, 0 ≤ p v n)
    (hs : ∀ v, HasSum (p v) 1)
    (hshift : ∀ v a b, p v a * p v b ≤ p v 0 * p v (a+b))
    (n : ℕ) :
    sequenceLaw p n ≤ groundMass p * (1 - ∑ j ∈ Finset.range n, sequenceLaw p j) := by
  let a := (tupleCode k).symm n
  let shift (b : Fin (k+1) → ℕ) : Fin (k+1) → ℕ := fun v => a v + b v
  let e (b : Fin (k+1) → ℕ) : ℕ := tupleCode k (shift b) - n
  have ha : tupleCode k a = n := (tupleCode k).apply_symm_apply n
  have he (b : Fin (k+1) → ℕ) : e b + n = tupleCode k (shift b) := by
    have hh := tupleCode_mono k a (shift b) (fun v => Nat.le_add_right _ _)
    rw [ha] at hh
    exact Nat.sub_add_cancel hh
  have hei : Function.Injective e := by
    intro b c h
    have hh : tupleCode k (shift b) = tupleCode k (shift c) := by
      rw [← he b, ← he c, h]
    have hbc := (tupleCode k).injective hh
    funext v
    exact Nat.add_left_cancel (congrFun hbc v)
  have hnon (b : Fin (k+1) → ℕ) : 0 ≤ jointLaw p b :=
    Finset.prod_nonneg fun v _ => hp v (b v)
  have hground : 0 ≤ groundMass p := hnon _
  have hseq := sequence_hasSum p hp hs
  have hseq_non (j : ℕ) : 0 ≤ sequenceLaw p j := hnon _
  let f (b : Fin (k+1) → ℕ) := jointLaw p a * jointLaw p b
  let g (j : ℕ) := groundMass p * sequenceLaw p (j+n)
  have hf : HasSum f (jointLaw p a) := by
    simpa [f] using (joint_hasSum p hp hs).mul_left (jointLaw p a)
  have hg : Summable g := ((summable_nat_add_iff n).2 hseq.summable).mul_left (groundMass p)
  have hfg (b : Fin (k+1) → ℕ) : f b ≤ g (e b) := by
    change jointLaw p a * jointLaw p b ≤
      groundMass p * jointLaw p ((tupleCode k).symm (e b+n))
    rw [he b, Equiv.symm_apply_apply]
    exact joint_shift p hp hshift a b
  have h := Summable.tsum_le_tsum_of_inj e hei
    (fun j _ => mul_nonneg hground (hseq_non (j+n))) hfg hf.summable hg
  rw [hf.tsum_eq] at h
  change jointLaw p a ≤ ∑' j, groundMass p * sequenceLaw p (j+n) at h
  rw [tsum_mul_left] at h
  have htail := hseq.summable.sum_add_tsum_nat_add n
  rw [hseq.tsum_eq] at htail
  have ht : (∑' j, sequenceLaw p (j+n)) =
      1 - ∑ j ∈ Finset.range n, sequenceLaw p j := by linarith
  rw [ht] at h
  exact h

theorem collective_fit (p : Fin (k+1) → ℕ → ℝ) (hp : ∀ v n, 0 ≤ p v n)
    (hs : ∀ v, HasSum (p v) 1)
    (hshift : ∀ v a b, p v a * p v b ≤ p v 0 * p v (a+b))
    {M : ℕ} (hM : (M : ℝ)*groundMass p ≤ 1) (n : ℕ) :
    (M : ℝ)*sequenceLaw p n ≤ 1 - ∑ j ∈ Finset.range n, sequenceLaw p j := by
  let r := 1 - ∑ j ∈ Finset.range n, sequenceLaw p j
  have hseq := sequence_hasSum p hp hs
  have ht := hseq.summable.sum_add_tsum_nat_add n
  rw [hseq.tsum_eq] at ht
  have he : r = ∑' j, sequenceLaw p (j+n) := by dsimp [r]; linarith
  have hr : 0 ≤ r := by
    rw [he]
    apply tsum_nonneg
    intro j
    unfold sequenceLaw jointLaw
    exact Finset.prod_nonneg (fun v _ => hp v _)
  calc
    _ ≤ (M : ℝ)*(groundMass p * r) :=
      mul_le_mul_of_nonneg_left (collective_tail p hp hs hshift n) (by positivity)
    _ = ((M : ℝ)*groundMass p)*r := by ring
    _ ≤ 1*r := mul_le_mul_of_nonneg_right hM hr
    _ = _ := one_mul _

/-- Exact collective capacity for any positive normalized component laws
with the stated ground uniqueness and shift domination. The upper direction
allows arbitrary pure states, not only phase records. -/
theorem exact_capacity {M : ℕ} (hM : 0 < M) (p : Fin (k+1) → ℕ → ℝ)
    (hp : ∀ v n, 0 < p v n) (hs : ∀ v, HasSum (p v) 1)
    (hmax : ∀ v n, n ≠ 0 → p v n < p v 0)
    (hshift : ∀ v a b, p v a * p v b ≤ p v 0 * p v (a+b)) :
    (∃ ψ : Fin M → FixedMarginal.Joint (Fin (k+1) → ℕ),
      Orthonormal ℂ ψ ∧ ∀ i, FixedMarginal.Fixed (jointLaw p) (ψ i)) ↔
      (M : ℝ)*groundMass p ≤ 1 := by
  constructor
  · rintro ⟨ψ,ho,hψ⟩
    have h := FixedMarginal.unrestricted_upper Finset.univ (jointLaw p) (fun _ => 0)
      (joint_pos p hp) (joint_unique_ground p hp hmax) ψ hψ ho
    simpa [groundMass] using h
  · intro hc
    have hn (a : Fin (k+1) → ℕ) : 0 ≤ jointLaw p a := (joint_pos p hp a).le
    have hpn (v : Fin (k+1)) (n : ℕ) : 0 ≤ p v n := (hp v n).le
    have hseq := sequence_hasSum p hpn hs
    have hseqn (n : ℕ) : 0 ≤ sequenceLaw p n := hn _
    obtain ⟨b,hb⟩ := Greedy.equal_probability_bins hM (sequenceLaw p) hseqn hseq
      (collective_fit p hpn hs hshift hc)
    let bins : (Fin (k+1) → ℕ) → Fin M := fun a => b (tupleCode k a)
    have hm (r : Fin M) : HasSum (fun a => if bins a = r then jointLaw p a else 0) (1/(M:ℝ)) := by
      have hh := ((tupleCode k).hasSum_iff).mpr (hb r)
      have he : (Greedy.mask (sequenceLaw p) b r ∘ tupleCode k) =
          (fun a => if bins a = r then jointLaw p a else 0) := by
        funext a
        by_cases h : bins a = r <;>
          simp [Function.comp_def, Greedy.mask, sequenceLaw, bins, show (b (tupleCode k a) = r) ↔ bins a = r from Iff.rfl, h]
      rw [he] at hh
      exact hh
    let ψ := FourierBins.record (jointLaw p) hn (joint_hasSum p hpn hs) bins
    have ho := FourierBins.orthogonal_records (jointLaw p) hn (joint_hasSum p hpn hs) bins hm
    refine ⟨ψ,ho,?_⟩
    intro i x y
    have h := FourierBins.records_marginals (jointLaw p) hn (joint_hasSum p hpn hs) bins i x y
    by_cases e : x=y <;>
      simpa [ψ, FixedMarginal.marginalA, FixedMarginal.marginalB,
        CountableSchmidt.marginalA, CountableSchmidt.marginalB, e] using h

#print axioms tupleCode_mono
#print axioms collective_tail
#print axioms collective_fit
#print axioms exact_capacity

end
end RelationalCompatibility.CollectiveCapacity
