import RelationalCompatibility.ArithmeticThermal
import RelationalCompatibility.FourierBins

/-! R30 single arithmetic block: the required tail inequality follows
from (n+1)(j+1) ≥ n+j+1. Collective ordering is a separate obligation. -/
namespace RelationalCompatibility.ArithmeticThermal
open Classical CountableSchmidt
noncomputable section

theorem raw_shift_bound {s : ℝ} (hs : 1 < s) (n j : ℕ) :
    raw s n * raw s j ≤ raw s (j+n) := by
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hj : 0 ≤ (j : ℝ) := by positivity
  have hbase : (j : ℝ) + n + 1 ≤ ((n : ℝ)+1)*((j : ℝ)+1) := by
    nlinarith [mul_nonneg hn hj]
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ (j : ℝ)+n+1) hbase (by linarith : 0 ≤ s)
  have h := inv_le_inv₀ (Real.rpow_pos_of_pos (by positivity : 0 < ((n : ℝ)+1)*((j : ℝ)+1)) s)
    (Real.rpow_pos_of_pos (by positivity : 0 < (j : ℝ)+n+1) s)
  have hi := h.mpr hpow
  rw [Real.mul_rpow (by positivity : 0 ≤ (n : ℝ)+1) (by positivity : 0 ≤ (j : ℝ)+1)] at hi
  have h₁ : (((n:ℝ)+1)^s) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) s).ne'
  have h₂ : (((j:ℝ)+1)^s) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) s).ne'
  have he : ((((n:ℝ)+1)^s)*(((j:ℝ)+1)^s))⁻¹ =
      ((((n:ℝ)+1)^s)⁻¹)*((((j:ℝ)+1)^s)⁻¹) := by
    field_simp [h₁,h₂] <;> ring
  rw [he] at hi
  simpa [raw, Nat.cast_add, add_assoc] using hi

theorem law_shift_bound {s : ℝ} (hs : 1 < s) (n j : ℕ) :
    law s n * raw s j ≤ law s (j+n) := by
  unfold law
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (raw_shift_bound hs n j) (le_of_lt (lt_trans zero_lt_one (Z_gt_one hs)))

theorem arithmetic_tail {s : ℝ} (hs : 1 < s) (n : ℕ) :
    Z s * law s n ≤ 1 - ∑ j ∈ Finset.range n, law s j := by
  have hp := (law_hasSum hs).summable
  have ht : Summable (fun j => law s (j+n)) := (summable_nat_add_iff n).2 hp
  have hl := (raw_summable hs).mul_left (law s n)
  have h := hl.tsum_le_tsum (fun j => law_shift_bound hs n j) ht
  rw [tsum_mul_left, ← Z] at h
  have he := hp.sum_add_tsum_nat_add n
  rw [(law_hasSum hs).tsum_eq] at he
  rw [mul_comm] 
  linarith

theorem law_unique_ground {s : ℝ} (hs : 1 < s) (n : ℕ) (hn : n ≠ 0) :
    law s n < law s 0 := by
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have hbase : (1 : ℝ) < (n : ℝ)+1 := by
    have h : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn'
    linarith
  have hpow := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) hbase (by linarith : 0 < s)
  have hraw : raw s n < raw s 0 := by
    unfold raw
    have hh := (inv_lt_inv₀ (Real.rpow_pos_of_pos (by positivity : 0 < (n : ℝ)+1) s)
      (by simp : (0 : ℝ) < (1 : ℝ)^s)).mpr (by simpa using hpow)
    simpa using hh
  exact div_lt_div_of_pos_right hraw (lt_trans zero_lt_one (Z_gt_one hs))

/-- The arithmetic lower bound for one full thermal spectrum, with no
finite truncation and exact preservation of both marginal matrices. -/
theorem single_arithmetic_lower {s : ℝ} (hs : 1 < s) {M : ℕ} (hM : 0 < M)
    (hcap : (M : ℝ) ≤ Z s) :
    ∃ ψ : Fin M → Joint ℕ, Orthonormal ℂ ψ ∧
      ∀ i x y, marginalA (ψ i) x y = (if x=y then (law s x : ℂ) else 0) ∧
        marginalB (ψ i) x y = (if x=y then (law s x : ℂ) else 0) := by
  apply FourierBins.tail_fit_encodes hM (law s) (fun n => (law_pos hs n).le) (law_hasSum hs)
  intro n
  exact (mul_le_mul_of_nonneg_right hcap (law_pos hs n).le).trans (arithmetic_tail hs n)

#print axioms arithmetic_tail
#print axioms law_unique_ground
#print axioms single_arithmetic_lower

end
end RelationalCompatibility.ArithmeticThermal
