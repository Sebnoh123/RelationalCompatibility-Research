import RelationalCompatibility.CollectiveCapacity
import RelationalCompatibility.ArithmeticCapacityLower

/-! R30/R33 arithmetic capacity specialization, conditional on checked
collective capacity and the checked single-law shift inequality. -/
namespace RelationalCompatibility.ArithmeticThermal
open Classical CollectiveCapacity
noncomputable section

theorem law_shift_domination {s : ℝ} (hs : 1 < s) (a b : ℕ) :
    law s a * law s b ≤ law s 0 * law s (a+b) := by
  have hZ : 0 ≤ Z s := le_of_lt (lt_trans zero_lt_one (Z_gt_one hs))
  calc
    law s a * law s b = (law s a * raw s b) / Z s := by
      change law s a * (raw s b / Z s) = _
      rw [mul_div_assoc]
    _ ≤ law s (b+a) / Z s := div_le_div_of_nonneg_right (law_shift_bound hs a b) hZ
    _ = law s 0 * law s (a+b) := by
      rw [law_ground, add_comm b a]
      ring

/-- Exact unrestricted pure-state capacity for every positive finite
number k+1 of arithmetic modes. The natural inequality M≤Z^(k+1)
is equivalent to M≤floor(Z^(k+1)); Z_eq_riemannZeta identifies Z. -/
theorem collective_arithmetic_capacity {s : ℝ} (hs : 1 < s) (k : ℕ)
    {M : ℕ} (hM : 0 < M) :
    (∃ ψ : Fin M → FixedMarginal.Joint (Fin (k+1) → ℕ),
      Orthonormal ℂ ψ ∧ ∀ i, FixedMarginal.Fixed (blockLaw s (k+1)) (ψ i)) ↔
      (M : ℝ) ≤ Z s ^ (k+1) := by
  have h := exact_capacity (k:=k) hM (fun _ => law s)
    (fun _ n => law_pos hs n) (fun _ => law_hasSum hs)
    (fun _ n hn => law_unique_ground hs n hn) (fun _ a b => law_shift_domination hs a b)
  have hground : groundMass (fun _ : Fin (k+1) => law s) = (1/Z s)^(k+1) :=
    block_ground s (k+1)
  rw [hground] at h
  have hZ : 0 < Z s := lt_trans zero_lt_one (Z_gt_one hs)
  rw [one_div_pow, mul_one_div, div_le_iff₀ (pow_pos hZ _), one_mul] at h
  exact h

#print axioms law_shift_domination
#print axioms collective_arithmetic_capacity

end
end RelationalCompatibility.ArithmeticThermal
