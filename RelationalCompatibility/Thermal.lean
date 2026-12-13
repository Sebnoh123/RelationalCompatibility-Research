import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! Two steps shared by the R29 and R33 arguments. Neither assumes a capacity formula. -/

namespace RelationalCompatibility

/-- Bessel's upper bound for records with the same squared ground coefficient.
The identification of this coefficient with the Gibbs weight is a *separate*
fixed-marginal purification argument. -/
theorem groundWeight_bound {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) {records : ι → E} (orth : Orthonormal ℂ records)
    {ground : E} (hunit : ‖ground‖ = 1) {p : ℝ}
    (hcoeff : ∀ i ∈ s, ‖inner ℂ (records i) ground‖ ^ 2 = p) :
    (s.card : ℝ) * p ≤ 1 := by
  have h := orth.sum_inner_products_le (s := s) ground
  rw [Finset.sum_congr rfl hcoeff, hunit] at h
  simpa using h

/-- One greedy allocation step: if the total remaining capacity is at least the
number of bins times the next weight, at least one bin can accommodate it.
This does not assert an infinite allocation or the equal-mass limit. -/
theorem exists_bin_that_fits {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (capacity : ι → ℝ) {p : ℝ} (h : (s.card : ℝ) * p ≤ ∑ i ∈ s, capacity i) :
    ∃ i ∈ s, p ≤ capacity i := by
  apply Finset.exists_le_of_sum_le hs (f := fun _ => p)
  simpa using h

#print axioms groundWeight_bound
#print axioms exists_bin_that_fits

end RelationalCompatibility
