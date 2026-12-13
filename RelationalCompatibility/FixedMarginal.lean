import RelationalCompatibility.Thermal
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! R29/R33: upper bound for arbitrary joint pure states with both
prescribed diagonal marginals, including excited-state degeneracies.
Only the largest probability must be unique. -/
namespace RelationalCompatibility.FixedMarginal
open Classical ComplexConjugate
noncomputable section

variable {I : Type*}

abbrev Side (I : Type*) := lp (fun _ : I => ℂ) 2
abbrev Joint (I : Type*) := lp (fun _ : I × I => ℂ) 2

def marginalA (ψ : Joint I) (i j : I) : ℂ :=
  ∑' k, ψ (i,k) * conj (ψ (j,k))
def marginalB (ψ : Joint I) (i j : I) : ℂ :=
  ∑' k, ψ (k,i) * conj (ψ (k,j))

def Fixed (p : I → ℝ) (ψ : Joint I) : Prop :=
  ∀ i j, marginalA ψ i j = (if i = j then (p i : ℂ) else 0) ∧
    marginalB ψ i j = (if i = j then (p i : ℂ) else 0)

private theorem square_summable {K : Type*} (f : Side K) :
    Summable (fun i => ‖f i‖ ^ 2) := by
  have h := (lp.memℓp f).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  have he : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simpa only [he, Real.rpow_natCast] using h

private def column (ψ : Joint I) (j : I) : Side I :=
  ⟨fun i => ψ (i,j), by
    apply memℓp_gen
    have he : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
    simp only [he, Real.rpow_natCast]
    exact (square_summable ψ).comp_injective
      (show Function.Injective (fun i : I => (i,j)) from
        fun _ _ h => congrArg Prod.fst h)⟩

private theorem column_apply (ψ : Joint I) (j i : I) :
    column ψ j i = ψ (i,j) := rfl

private theorem column_inner (ψ : Joint I) (i j : I) :
    inner ℂ (column ψ i) (column ψ j) = marginalB ψ j i := by
  rw [lp.inner_eq_tsum, marginalB]
  apply tsum_congr
  intro k
  rw [RCLike.inner_apply, column_apply, column_apply]

private def normalizedColumn (p : I → ℝ) (ψ : Joint I) (j : I) : Side I :=
  ((Real.sqrt (p j) : ℂ)⁻¹) • column ψ j

private theorem columns_orthonormal (p : I → ℝ) (hp : ∀ i, 0 < p i)
    (ψ : Joint I) (hψ : Fixed p ψ) :
    Orthonormal ℂ (normalizedColumn p ψ) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [normalizedColumn, normalizedColumn, inner_smul_left, inner_smul_right,
    column_inner, (hψ j i).2]
  by_cases e : i = j
  · subst j
    simp only [if_pos rfl, map_inv₀, Complex.conj_ofReal]
    have hs : (↑(Real.sqrt (p i)) : ℂ) * ↑(Real.sqrt (p i)) = ↑(p i) := by
      exact_mod_cast Real.mul_self_sqrt (hp i).le
    have hn : (↑(Real.sqrt (p i)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (hp i)).ne'
    rw [← hs]
    field_simp <;> simp
  · simp [e, Ne.symm e]

private theorem row_mass (p : I → ℝ) (ψ : Joint I) (hψ : Fixed p ψ) (i : I) :
    HasSum (fun j => ‖ψ (i,j)‖ ^ 2) (p i) := by
  have hs := (square_summable ψ).comp_injective
    (show Function.Injective (fun j : I => (i,j)) from
      fun _ _ h => congrArg Prod.snd h)
  have h : (∑' j, ‖ψ (i,j)‖ ^ 2) = p i := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum]
    have he := (hψ i i).1
    simp only [if_pos rfl, marginalA, Complex.mul_conj'] at he
    push_cast
    exact he
  exact h ▸ hs.hasSum

/-- Scalar saturation of Bessel. Strictness is needed only away from
the one distinguished ground weight. -/
theorem saturated_ground {p a : I → ℝ} (ground : I) (hp : ∀ i, 0 < p i)
    (hmax : ∀ i ≠ ground, p i < p ground) (ha : ∀ i, 0 ≤ a i)
    (hs : HasSum a (p ground))
    (hb : Summable (fun i => a i / p i))
    (hbound : (∑' i, a i / p i) ≤ 1) :
    a ground = p ground := by
  have hle : ∀ i, a i / p ground ≤ a i / p i := by
    intro i
    have hi : p i ≤ p ground := by
      by_cases e : i = ground
      · simp [e]
      · exact (hmax i e).le
    exact div_le_div_of_nonneg_left (ha i) (hp i) hi
  have hs' : HasSum (fun i => a i / p ground) 1 := by
    simpa [div_eq_mul_inv, (hp ground).ne'] using hs.mul_right (p ground)⁻¹
  have hz : ∀ i ≠ ground, a i = 0 := by
    intro i hi
    by_contra hn
    have hpos : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hn)
    have hlt : a i / p ground < a i / p i :=
      div_lt_div_of_pos_left hpos (hp i) (hmax i hi)
    have hh := hs'.summable.tsum_lt_tsum hle hlt hb
    rw [hs'.tsum_eq] at hh
    exact (not_lt_of_ge hbound) hh
  have hh : HasSum a (a ground) := hasSum_single ground hz
  exact hh.unique hs

/-- The actual matrix entry forced by both marginals. No diagonal
Schmidt-form assumption on ψ is made. -/
theorem ground_entry (p : I → ℝ) (ground : I) (hp : ∀ i, 0 < p i)
    (hmax : ∀ i ≠ ground, p i < p ground) (ψ : Joint I) (hψ : Fixed p ψ) :
    ‖ψ (ground,ground)‖ ^ 2 = p ground := by
  let u := normalizedColumn p ψ
  let e : Side I := lp.single 2 ground 1
  have hu : Orthonormal ℂ u := columns_orthonormal p hp ψ hψ
  have he : ‖e‖ = 1 := by simp [e]
  have hterm (j : I) :
      ‖inner ℂ (u j) e‖ ^ 2 = ‖ψ (ground,j)‖ ^ 2 / p j := by
    change ‖inner ℂ (u j) (lp.single 2 ground 1)‖ ^ 2 = _
    rw [lp.inner_single_right, RCLike.inner_apply']
    simp only [mul_one, Complex.norm_conj]
    change ‖((Real.sqrt (p j) : ℂ)⁻¹) * ψ (ground,j)‖ ^ 2 = _
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt (hp j).le]
    rw [div_eq_mul_inv, mul_comm]
  have hfinite (s : Finset I) : ∑ j ∈ s, ‖ψ (ground,j)‖ ^ 2 / p j ≤ 1 := by
    have h := hu.sum_inner_products_le (s:=s) e
    simpa only [hterm, he, one_pow] using h
  have hb : Summable (fun j => ‖ψ (ground,j)‖ ^ 2 / p j) :=
    summable_of_sum_le (fun j => div_nonneg (sq_nonneg _) (hp j).le) hfinite
  exact saturated_ground (a := fun j => ‖ψ (ground,j)‖ ^ 2) ground hp hmax (fun _ => sq_nonneg _)
    (row_mass p ψ hψ ground) hb (hb.tsum_le_of_sum_le hfinite)

/-- R29/R33 universal upper bound, for arbitrary orthonormal records in
the full joint Hilbert space, and the same two fixed marginal matrices. -/
theorem unrestricted_upper {J : Type*} (s : Finset J) (p : I → ℝ) (ground : I)
    (hp : ∀ i, 0 < p i) (hmax : ∀ i ≠ ground, p i < p ground)
    (ψ : J → Joint I) (hψ : ∀ j, Fixed p (ψ j)) (ho : Orthonormal ℂ ψ) :
    (s.card : ℝ) * p ground ≤ 1 := by
  let e : Joint I := lp.single 2 (ground,ground) 1
  apply groundWeight_bound s ho (ground:=e) (by simp [e])
  intro j _
  change ‖inner ℂ (ψ j) (lp.single 2 (ground,ground) 1)‖ ^ 2 = _
  rw [lp.inner_single_right, RCLike.inner_apply']
  simpa using ground_entry p ground hp hmax (ψ j) (hψ j)

#print axioms saturated_ground
#print axioms ground_entry
#print axioms unrestricted_upper

end
end RelationalCompatibility.FixedMarginal
