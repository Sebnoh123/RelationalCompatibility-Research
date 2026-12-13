import RelationalCompatibility.CountableProduct
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! R52 arithmetic specialization: the index n : ℕ represents the positive
integer n+1, so index zero is the unique ground. Z is the absolutely
convergent real Dirichlet series, with an explicit bridge to riemannZeta.
No finite approximation or unrestricted purification capacity is asserted. -/

namespace RelationalCompatibility.ArithmeticThermal
open Classical CountableSchmidt
noncomputable section

def raw (s : ℝ) (n : ℕ) : ℝ := (((n : ℝ) + 1) ^ s)⁻¹

def Z (s : ℝ) : ℝ := ∑' n, raw s n

def law (s : ℝ) (n : ℕ) : ℝ := raw s n / Z s

theorem raw_pos (s : ℝ) (n : ℕ) : 0 < raw s n := by
  unfold raw
  positivity

theorem raw_summable {s : ℝ} (hs : 1 < s) : Summable (raw s) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hs
  have h' := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ s)⁻¹) 1).2 h
  simpa [raw, Nat.cast_add] using h'

theorem Z_gt_one {s : ℝ} (hs : 1 < s) : 1 < Z s := by
  have h := (raw_summable hs).sum_le_tsum ({0,1} : Finset ℕ)
    (fun n _ => (raw_pos s n).le)
  have h0 : raw s 0 = 1 := by simp [raw]
  have h1 := raw_pos s 1
  change _ ≤ Z s at h
  simp [h0] at h
  linarith

theorem law_pos {s : ℝ} (hs : 1 < s) (n : ℕ) : 0 < law s n :=
  div_pos (raw_pos s n) (lt_trans zero_lt_one (Z_gt_one hs))

theorem law_hasSum {s : ℝ} (hs : 1 < s) : HasSum (law s) 1 := by
  have h : HasSum (raw s) (Z s) := (raw_summable hs).hasSum
  have hZ : Z s ≠ 0 := (lt_trans zero_lt_one (Z_gt_one hs)).ne'
  simpa [law, div_eq_mul_inv, hZ] using h.mul_right (Z s)⁻¹

theorem law_ground (s : ℝ) : law s 0 = 1 / Z s := by
  simp [law, raw]

/-- The real normalizer is exactly Mathlib's zeta function on the real
absolutely convergent half-line. -/
theorem Z_eq_riemannZeta {s : ℝ} (hs : 1 < s) :
    (Z s : ℂ) = riemannZeta (s : ℂ) := by
  rw [Z, Complex.ofReal_tsum, zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs)]
  apply tsum_congr
  intro n
  unfold raw
  rw [Complex.ofReal_inv, Complex.ofReal_cpow (by positivity : 0 ≤ (n : ℝ) + 1)]
  simp [one_div]

/-- A k-component arithmetic block retains all positive-integer tuples. -/
def blockLaw (s : ℝ) (k : ℕ) (a : Fin k → ℕ) : ℝ :=
  productLaw (law s) a

theorem block_nonneg {s : ℝ} (hs : 1 < s) (k : ℕ) (a : Fin k → ℕ) :
    0 ≤ blockLaw s k a := productLaw_nonneg (law s) (fun n => (law_pos hs n).le) a

theorem block_hasSum {s : ℝ} (hs : 1 < s) (k : ℕ) :
    HasSum (blockLaw s k) 1 :=
  productLaw_hasSum (law s) (fun n => (law_pos hs n).le) (law_hasSum hs)

theorem block_ground (s : ℝ) (k : ℕ) :
    blockLaw s k (fun _ => 0) = (1 / Z s)^k := by
  simp [blockLaw, productLaw, law_ground]

/-- Exact full-spectrum R52 specialization. The Book's parameter is
the actual ground weight; block_ground and Z_eq_riemannZeta identify it
with ζ(s)^(-k), without a dependent cast of the control book. -/
theorem arithmetic_accessible {s B : ℝ} (hs : 1 < s) (k : ℕ)
    (hg : 1/2 < blockLaw s k (fun _ => 0)) (hg' : blockLaw s k (fun _ => 0) < 1)
    {M : ℕ} (hM : 2 ≤ M) :
    (∃ A : Sector.Book (blockLaw s k (fun _ => 0)) B, Fintype.card A.I = M ∧
      Orthonormal ℂ (fun i : A.I =>
        productRecord (blockLaw s k) (block_nonneg hs k) (block_hasSum hs k)
          (fun _ => 0) A.graph (A.word i))) ↔
      criticalBudget (-Real.log ((1-(1/Z s)^k)/((1/Z s)^k))) < B := by
  have h := accessible_full_product (blockLaw s k) (block_nonneg hs k)
    (block_hasSum hs k) (fun _ => 0) hg hg' hM (B:=B)
  rw [← block_ground s k]
  exact h

#print axioms Z_eq_riemannZeta
#print axioms block_hasSum
#print axioms block_ground
#print axioms arithmetic_accessible

end
end RelationalCompatibility.ArithmeticThermal
