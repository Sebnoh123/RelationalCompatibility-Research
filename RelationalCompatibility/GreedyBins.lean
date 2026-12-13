import RelationalCompatibility.Thermal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! R29/R33: exact equal-mass bins for a countable law satisfying the
tail-fit condition. The allocation is deterministic once classical choice
is fixed. No infinite allocation is assumed as a hypothesis. -/

namespace RelationalCompatibility.Greedy
open Classical
noncomputable section

variable {J : Type*} [Fintype J] [Nonempty J]

private def pick (p : ℝ) (c : J → ℝ) : J :=
  if h : ∃ j, p ≤ c j then Classical.choose h else Classical.choice inferInstance

private theorem pick_fits (p : ℝ) (c : J → ℝ) (h : ∃ j, p ≤ c j) :
    p ≤ c (pick p c) := by
  unfold pick
  rw [dif_pos h]
  exact Classical.choose_spec h

private def residual (p : ℕ → ℝ) (r : ℝ) : ℕ → J → ℝ
  | 0 => fun _ => r
  | n+1 => fun j => residual p r n j -
      (if j = pick (p n) (residual p r n) then p n else 0)

def assignment (p : ℕ → ℝ) (r : ℝ) (n : ℕ) : J :=
  pick (p n) (residual p r n)

def mask (p : ℕ → ℝ) (b : ℕ → J) (j : J) (n : ℕ) : ℝ :=
  if b n = j then p n else 0

private theorem residual_sum (p : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    ∑ j : J, residual p r n j = (Fintype.card J : ℝ) * r - ∑ i ∈ Finset.range n, p i := by
  induction n with
  | zero => simp [residual]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ← ih]
    simp only [residual, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem residual_nonneg (p : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hfit : ∀ n, (Fintype.card J : ℝ) * p n ≤
      (Fintype.card J : ℝ) * r - ∑ i ∈ Finset.range n, p i) (n : ℕ) (j : J) :
    0 ≤ residual p r n j := by
  induction n generalizing j with
  | zero => exact hr
  | succ n ih =>
    have h : ∃ i : J, p n ≤ residual p r n i := by
      have hh := hfit n
      rw [← residual_sum (J:=J) p r n] at hh
      obtain ⟨i,_,hi⟩ := exists_bin_that_fits
        (s:=Finset.univ) Finset.univ_nonempty (residual p r n) (by simpa using hh)
      exact ⟨i,hi⟩
    change 0 ≤ residual p r n j - (if j = pick (p n) (residual p r n) then p n else 0)
    by_cases hj : j = pick (p n) (residual p r n)
    · rw [if_pos hj, hj]
      exact sub_nonneg.mpr (pick_fits _ _ h)
    · rw [if_neg hj, sub_zero]
      exact ih j

private theorem residual_mask (p : ℕ → ℝ) (r : ℝ) (n : ℕ) (j : J) :
    residual p r n j = r - ∑ i ∈ Finset.range n, mask p (assignment p r) j i := by
  induction n with
  | zero => simp [residual]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ← ih]
    change residual p r n j - (if j = pick (p n) (residual p r n) then p n else 0) =
      residual p r n j - mask p (assignment p r) j n
    simp [mask, assignment, eq_comm]

/-- Every bin has mass exactly r when the total mass is card(J)*r and
each next item fits the average residual. This is a countably infinite
allocation, not a finite-prefix approximation. -/
theorem equal_mass (p : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r) (hp : ∀ n, 0 ≤ p n)
    (hs : HasSum p ((Fintype.card J : ℝ) * r))
    (hfit : ∀ n, (Fintype.card J : ℝ) * p n ≤
      (Fintype.card J : ℝ) * r - ∑ i ∈ Finset.range n, p i) :
    ∃ b : ℕ → J, ∀ j, HasSum (mask p b j) r := by
  let b : ℕ → J := assignment p r
  have hn : ∀ j n, 0 ≤ mask p b j n := by
    intro j n; unfold mask; split <;> simp [hp]
  have hle : ∀ j n, mask p b j n ≤ p n := by
    intro j n; unfold mask; split <;> simp [hp]
  have hsum : ∀ j, Summable (mask p b j) :=
    fun j => Summable.of_nonneg_of_le (hn j) (hle j) hs.summable
  have hmass : ∀ j, (∑' n, mask p b j n) ≤ r := by
    intro j
    apply Real.tsum_le_of_sum_range_le (hn j)
    intro n
    have h := residual_nonneg p r hr hfit n j
    rw [residual_mask] at h
    exact sub_nonneg.mp h
  have htotal : (∑ j : J, ∑' n, mask p b j n) = (Fintype.card J : ℝ) * r := by
    have h := hasSum_sum (s:=Finset.univ) (fun j _ => (hsum j).hasSum)
    have hpoint : (fun n => ∑ j : J, mask p b j n) = p := by
      funext n
      simp [mask, Finset.sum_ite_eq]
    rw [hpoint] at h
    exact h.unique hs
  refine ⟨b,fun j => ?_⟩
  have he : (∑' n, mask p b j n) = r := by
    by_contra h
    have hlt : (∑' n, mask p b j n) < r := lt_of_le_of_ne (hmass j) h
    have hh : (∑ i : J, ∑' n, mask p b i n) < ∑ _ : J, r :=
      Finset.sum_lt_sum (fun i _ => hmass i) ⟨j,Finset.mem_univ j,hlt⟩
    rw [htotal] at hh
    simpa using hh
  exact he ▸ (hsum j).hasSum

/-- R29/R33 allocation obligation with M positive bins and normalized
law. Equal mass refers to sums of original weights, never to split atoms. -/
theorem equal_probability_bins {M : ℕ} (hM : 0 < M) (p : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hs : HasSum p 1)
    (hfit : ∀ n, (M : ℝ) * p n ≤ 1 - ∑ i ∈ Finset.range n, p i) :
    ∃ b : ℕ → Fin M, ∀ j, HasSum (mask p b j) (1/(M:ℝ)) := by
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  have hpos : (0 : ℝ) < M := by exact_mod_cast hM
  have he : (M : ℝ) * (1/(M:ℝ)) = 1 := by field_simp
  apply equal_mass (J:=Fin M) p (1/(M:ℝ)) (by positivity) hp
  · rw [Fintype.card_fin, he]
    exact hs
  · intro n
    rw [Fintype.card_fin, he]
    exact hfit n

#print axioms equal_mass
#print axioms equal_probability_bins
end
end RelationalCompatibility.Greedy
