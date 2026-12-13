import RelationalCompatibility.ArithmeticCapacityLower
import RelationalCompatibility.FixedMarginal

/-! Exact single-spectrum capacity, R30, combining two independently
CI-verified directions. The normalizer is Mathlib's zeta on s>1.
The theorem states the integer inequality equivalent to floor capacity. -/
namespace RelationalCompatibility.ArithmeticThermal
open Classical
noncomputable section

theorem single_arithmetic_exact {s : ℝ} (hs : 1 < s) {M : ℕ} (hM : 0 < M) :
    (∃ ψ : Fin M → FixedMarginal.Joint ℕ, Orthonormal ℂ ψ ∧
      ∀ i, FixedMarginal.Fixed (law s) (ψ i)) ↔ (M : ℝ) ≤ Z s := by
  constructor
  · rintro ⟨ψ,ho,hψ⟩
    have h := FixedMarginal.unrestricted_upper Finset.univ (law s) 0
      (law_pos hs) (law_unique_ground hs) ψ hψ ho
    have h' : (M : ℝ) * (1/Z s) ≤ 1 := by
      simpa [law_ground] using h
    have hz : 0 < Z s := lt_trans zero_lt_one (Z_gt_one hs)
    rw [mul_one_div, div_le_iff₀ hz, one_mul] at h'
    exact h'
  · intro hc
    obtain ⟨ψ,ho,hψ⟩ := single_arithmetic_lower hs hM hc
    refine ⟨ψ,ho,?_⟩
    intro i x y
    have h := hψ i x y
    by_cases e : x=y <;>
      simpa [FixedMarginal.marginalA, FixedMarginal.marginalB,
        CountableSchmidt.marginalA, CountableSchmidt.marginalB,e] using h

#print axioms single_arithmetic_exact
end
end RelationalCompatibility.ArithmeticThermal
