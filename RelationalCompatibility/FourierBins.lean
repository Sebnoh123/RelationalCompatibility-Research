import RelationalCompatibility.CountableSchmidt
import RelationalCompatibility.GreedyBins
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Ring.GeomSum

/-! R29/R33: exact Fourier encoding of an equal-mass partition in the
original joint Hilbert space, with both fixed marginal matrices. -/

namespace RelationalCompatibility.FourierBins
open Classical PhaseGraph CountableSchmidt
noncomputable section

def root (M : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)

def angle {M : ℕ} (i r : Fin M) : ℝ :=
  2 * Real.pi * (i.val : ℝ) * (r.val : ℝ) / M

private theorem root_sum {M d : ℕ} (hd : 0 < d) (hdM : d < M) :
    ∑ r ∈ Finset.range M, (root M ^ d) ^ r = 0 := by
  have hM : M ≠ 0 := by omega
  have hroot : IsPrimitiveRoot (root M) M := Complex.isPrimitiveRoot_exp M hM
  have hn : root M ^ d ≠ 1 := by
    intro he
    have hdiv := (hroot.pow_eq_one_iff_dvd d).mp he
    exact (not_le_of_gt hdM) (Nat.le_of_dvd hd hdiv)
  have hp : (root M ^ d)^M = 1 := by
    rw [← pow_mul, Nat.mul_comm d M, pow_mul, hroot.pow_eq_one, one_pow]
  have h := mul_neg_geom_sum (root M ^ d) M
  rw [hp, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hn.symm)

private theorem phase_delta {M : ℕ} (i j r : Fin M) (hij : i.val ≤ j.val) :
    phase (angle j r - angle i r) = (root M ^ (j.val-i.val)) ^ r.val := by
  rw [← pow_mul, root, ← Complex.exp_nat_mul, phase, angle, angle]
  congr 1
  push_cast [Nat.cast_sub hij]
  ring

private theorem phase_sum_lt {M : ℕ} (i j : Fin M) (hij : i.val < j.val) :
    ∑ r : Fin M, phase (angle j r - angle i r) = 0 := by
  simp_rw [phase_delta i j _ hij.le]
  rw [Fin.sum_univ_eq_sum_range]
  exact root_sum (by omega : 0 < j.val-i.val) (by omega : j.val-i.val < M)

private theorem mass_fibre {I : Type*} {M : ℕ} (p : I → ℝ) (b : I → Fin M)
    (r : Fin M) (h : HasSum (fun n => if b n = r then p n else 0) (1/(M:ℝ))) :
    (∑' n : {n : I // b n = r}, p n.val) = 1/(M:ℝ) := by
  let e : {n : I // b n = r} → I := Subtype.val
  have he : Function.Injective e := Subtype.val_injective
  have hoff : ∀ n ∉ Set.range e, (if b n = r then p n else 0) = 0 := by
    intro n hn
    have hne : b n ≠ r := fun hh => hn ⟨⟨n,hh⟩,rfl⟩
    simp [hne]
  have hh := (he.hasSum_iff hoff).mpr h
  have hs : HasSum (fun n : {n : I // b n = r} => p n.val) (1/(M:ℝ)) := by
    convert hh using 1
    funext n
    simp [Function.comp_def, e, n.property]
  exact hs.tsum_eq

def record {I : Type*} {M : ℕ} (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : HasSum p 1) (b : I → Fin M) (i : Fin M) : Joint I :=
  state p (fun n => angle i (b n)) hp hs.summable

theorem records_marginals {I : Type*} {M : ℕ} (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : HasSum p 1) (b : I → Fin M) (i : Fin M) (x y : I) :
    marginalA (record p hp hs b i) x y = (if x = y then (p x : ℂ) else 0) ∧
    marginalB (record p hp hs b i) x y = (if x = y then (p x : ℂ) else 0) :=
  both_marginals p (fun n => angle i (b n)) hp hs.summable x y

theorem orthogonal_records {I : Type*} {M : ℕ} (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : HasSum p 1) (b : I → Fin M)
    (hm : ∀ r, HasSum (fun n => if b n = r then p n else 0) (1/(M:ℝ))) :
    Orthonormal ℂ (record p hp hs b) := by
  have hzero (i j : Fin M) (hij : i.val < j.val) :
      inner ℂ (record p hp hs b i) (record p hp hs b j) = 0 := by
    unfold record
    rw [inner_state]
    rw [grouped_phase_sum p hp hs.summable b (fun _ => 1/(M:ℝ))
      (fun r => angle j r - angle i r) (fun r => mass_fibre p b r (hm r))]
    rw [← Finset.mul_sum, phase_sum_lt i j hij, mul_zero]
  apply orthonormal_iff_ite.mpr
  intro i j
  by_cases he : i = j
  · subst j
    rw [if_pos rfl]
    exact normalized p (fun n => angle i (b n)) hp hs
  · rw [if_neg he]
    have hn : i.val ≠ j.val := fun h => he (Fin.ext h)
    rcases lt_or_gt_of_ne hn with h | h
    · exact hzero i j h
    · exact inner_eq_zero_symm.mp (hzero j i h)

/-- The tail-fit criterion suffices for M orthonormal pure records on
the full countable joint space, with the original prescribed marginals. -/
theorem tail_fit_encodes {M : ℕ} (hM : 0 < M) (p : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1)
    (hfit : ∀ n, (M : ℝ)*p n ≤ 1 - ∑ i ∈ Finset.range n, p i) :
    ∃ ψ : Fin M → Joint ℕ, Orthonormal ℂ ψ ∧
      ∀ i x y, marginalA (ψ i) x y = (if x=y then (p x : ℂ) else 0) ∧
        marginalB (ψ i) x y = (if x=y then (p x : ℂ) else 0) := by
  obtain ⟨b,hb⟩ := Greedy.equal_probability_bins hM p hp hs hfit
  have hm (r : Fin M) : HasSum (fun n => if b n = r then p n else 0) (1/(M:ℝ)) := by
    have he : (fun n => if b n = r then p n else 0) = Greedy.mask p b r := by
      funext n
      by_cases h : b n = r <;> simp [Greedy.mask, h]
    rw [he]
    exact hb r
  refine ⟨record p hp hs b, orthogonal_records p hp hs b hm, ?_⟩
  intro i x y
  by_cases h : x=y <;> simpa [h] using records_marginals p hp hs b i x y

#print axioms phase_sum_lt
#print axioms orthogonal_records
#print axioms tail_fit_encodes

end
end RelationalCompatibility.FourierBins
