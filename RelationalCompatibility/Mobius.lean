import RelationalCompatibility.Scalar
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The sharp scalar R42 disk bound and its use in R49. No graph induction
or simultaneous realization of subtree controls is built into these estimates. -/

namespace RelationalCompatibility

theorem one_add_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ≠ 0 := by
  intro h
  have he : z = -1 := by linear_combination h
  simp [he] at hz

private theorem disk_contraction {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r < 1) :
    ‖(z + (↑(r ^ 2) : ℂ)) / (1 + z)‖ ≤ r := by
  have hr₀ := (norm_nonneg z).trans hz
  have hd := norm_pos_iff.mpr (one_add_ne_zero_of_norm_lt_one (hz.trans_lt hr))
  rw [norm_div, div_le_iff₀ hd]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr₀ (norm_nonneg _))).mp
  -- The difference of the two squared sides factors without dividing by r.
  have h := mul_nonneg (sub_nonneg.mpr (show r ^ 2 ≤ 1 by
    simpa using (sq_le_sq₀ hr₀ zero_le_one).mpr hr.le))
    (sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg z) hr₀).mpr hz))
  simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im] at h ⊢
  linarith only [h]

private theorem center_norm_sq (t : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖1 - (t : ℂ) * w‖ ^ 2 = (1 - t) ^ 2 + t * ‖w - 1‖ ^ 2 := by
  have hw₂ : ‖w‖ ^ 2 = 1 := by rw [hw]; norm_num
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    Complex.one_im] at hw₂ ⊢
  linear_combination (t ^ 2 - t) * hw₂

private theorem center_length {r : ℝ} (hd : 0 < 1 - r ^ 2) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖1 - (↑(r ^ 2) : ℂ) * w‖ / (1 - r ^ 2) =
      Real.sqrt (1 + (r * ‖w - 1‖ / (1 - r ^ 2)) ^ 2) := by
  have hs : (‖1 - (↑(r ^ 2) : ℂ) * w‖ / (1 - r ^ 2)) ^ 2 =
      1 + (r * ‖w - 1‖ / (1 - r ^ 2)) ^ 2 := by
    rw [div_pow, center_norm_sq _ hw]
    field_simp [hd.ne']
  rw [← hs, Real.sqrt_sq (div_nonneg (norm_nonneg _) hd.le)]

private theorem scaled_mobius_eq {z : ℂ} (r : ℝ) (w : ℂ) (hden : 1 + z ≠ 0) :
    ((1 - r ^ 2 : ℝ) : ℂ) * ((1 + w * z) / (1 + z)) =
      (1 - (↑(r ^ 2) : ℂ) * w) + (w - 1) * ((z + (↑(r ^ 2) : ℂ)) / (1 + z)) := by
  push_cast
  field_simp [hden]
  ring

/-- For a unit edge multiplier and a closed disk strictly inside the unit circle,
the norm of the deletion factor is at most `sqrt (1 + u²) + u = exp (arsinh u)`,
where `u = r ‖w - 1‖ / (1 - r²)`. This includes the collapsed disk and `w = 1`. -/
theorem mobius_disk_bound {z w : ℂ} {r : ℝ} (hw : ‖w‖ = 1) (hz : ‖z‖ ≤ r) (hr : r < 1) :
    ‖(1 + w * z) / (1 + z)‖ ≤ Real.exp (Real.arsinh (r * ‖w - 1‖ / (1 - r ^ 2))) := by
  have hr₀ := (norm_nonneg z).trans hz
  have hd : 0 < 1 - r ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hr) (show 0 < 1 + r by linarith)]
  have hden := one_add_ne_zero_of_norm_lt_one (hz.trans_lt hr)
  -- Decompose the scaled image into its center term and a disk error.
  have h := calc
    ‖((1 - r ^ 2 : ℝ) : ℂ) * ((1 + w * z) / (1 + z))‖
        ≤ ‖1 - (↑(r ^ 2) : ℂ) * w‖ + ‖(w - 1) * ((z + (↑(r ^ 2) : ℂ)) / (1 + z))‖ := by
          rw [scaled_mobius_eq r w hden]; exact norm_add_le _ _
    _ ≤ ‖1 - (↑(r ^ 2) : ℂ) * w‖ + ‖w - 1‖ * r := by
          rw [norm_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (disk_contraction hz hr)
            (norm_nonneg _))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd] at h
  rw [Real.exp_arsinh, ← center_length hd hw, ← add_div]
  apply (le_div_iff₀ hd).mpr
  linarith only [h]

-- A boundary point b has the explicit inverse z = (b-r²)/(1-b).
private theorem boundary_preimage {b : ℂ} {r : ℝ} (hb : ‖b‖ = r) (hr : r < 1) :
    ∃ z : ℂ, ‖z‖ = r ∧ (z + (↑(r ^ 2) : ℂ)) / (1 + z) = b := by
  have hr₀ : 0 ≤ r := hb ▸ norm_nonneg b
  have hden : 1 - b ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    rw [← he, norm_one] at hb
    linarith
  let z := (b - (↑(r ^ 2) : ℂ)) / (1 - b)
  have hz : ‖z‖ = r := by
    dsimp [z]
    rw [norm_div, div_eq_iff (norm_ne_zero_iff.mpr hden)]
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr₀ (norm_nonneg _))).mp
    have hb₂ := congrArg (fun a : ℝ => a ^ 2) hb
    change ‖b‖ ^ 2 = r ^ 2 at hb₂
    simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im] at hb₂ ⊢
    linear_combination (1 - r ^ 2) * hb₂
  refine ⟨z, hz, (div_eq_iff (one_add_ne_zero_of_norm_lt_one (hz.trans_lt hr))).mpr ?_⟩
  dsimp [z]
  field_simp [hden]
  ring

-- Pick b on the boundary so d*b has the phase of c. Polar decomposition
-- works for c = 0 or d = 0 as well; only a unit phase occurs in the denominator.
private theorem aligned_boundary (c d : ℂ) {r : ℝ} (hr₀ : 0 ≤ r) :
    ∃ b : ℂ, ‖b‖ = r ∧ ‖c + d * b‖ = ‖c‖ + ‖d‖ * r := by
  let phase (a : ℂ) := Complex.exp ((a.arg : ℂ) * Complex.I)
  have hunit (a : ℂ) : ‖phase a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let b := (r : ℂ) * phase c / phase d
  refine ⟨b, ?_, ?_⟩
  · simp [b, hunit, Real.norm_eq_abs, abs_of_nonneg hr₀]
  · have he : c + d * b = ((‖c‖ + ‖d‖ * r : ℝ) : ℂ) * phase c := calc
          _ = (‖c‖ : ℂ) * phase c + ((‖d‖ : ℂ) * phase d) * b := by
            rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
          _ = _ := by
            dsimp only [b]
            push_cast
            field_simp [show phase d ≠ 0 from Complex.exp_ne_zero _]
    rw [he, norm_mul, hunit, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    positivity

/-- The scalar disk bound is attained on its boundary, including the cases r = 0
and w = 1. Together with `mobius_disk_bound` this identifies the actual maximum. -/
theorem mobius_disk_attained {w : ℂ} {r : ℝ} (hw : ‖w‖ = 1) (hr₀ : 0 ≤ r) (hr : r < 1) :
    ∃ z : ℂ, ‖z‖ = r ∧ ‖(1 + w * z) / (1 + z)‖ =
      Real.exp (Real.arsinh (r * ‖w - 1‖ / (1 - r ^ 2))) := by
  have hd : 0 < 1 - r ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hr) (show 0 < 1 + r by linarith)]
  obtain ⟨b, hb, ha⟩ := aligned_boundary (1 - (↑(r ^ 2) : ℂ) * w) (w - 1) hr₀
  obtain ⟨z, hz, hmap⟩ := boundary_preimage hb hr
  refine ⟨z, hz, ?_⟩
  have he := scaled_mobius_eq r w (one_add_ne_zero_of_norm_lt_one (hz.trans_lt hr))
  rw [hmap] at he
  have h := congrArg (fun t : ℂ => ‖t‖) he
  dsimp only at h
  rw [ha, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd] at h
  rw [Real.exp_arsinh, ← center_length hd hw, ← add_div, eq_div_iff hd.ne']
  linarith only [h]

/-- R42 upper amplification in the coordinates used by R49. This controls the actual
complex Möbius factor; the scalar formula is not assumed as a hypothesis. -/
theorem mobius_phase_le {z : ℂ} {x : ℝ} (hx : 0 < x) (hz : ‖z‖ ≤ Real.exp (-x)) (θ : ℝ) :
    ‖(1 + Complex.exp (Complex.I * θ) * z) / (1 + z)‖ ≤
      Real.exp (Real.arsinh (|Real.sin (θ / 2)| / Real.sinh x)) := by
  have hr : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have h := mobius_disk_bound (Complex.norm_exp_I_mul_ofReal θ) hz hr
  have hd : 1 - Real.exp (-x) ^ 2 = 2 * Real.exp (-x) * Real.sinh x := by
    rw [Real.sinh_eq, Real.exp_neg]
    field_simp
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), hd] at h
  convert h using 3
  field_simp [(Real.sinh_pos_iff.mpr hx).ne', Real.exp_ne_zero]

/-- R49 local product step. Each already-controlled neighbor contributes its actual
Möbius factor. An inclusive incident budget preserves the disk, even for an empty
neighbor set and for angles of either sign. No graph identity is assumed or proved. -/
theorem incident_product_bound {ι : Type*} (s : Finset ι) (θ : ι → ℝ) (z : ι → ℂ)
    {L x : ℝ} (hx : 0 < x) (hz : ∀ i ∈ s, ‖z i‖ ≤ Real.exp (-x))
    (hb : ∑ i ∈ s, |θ i| ≤ 2 * (L - x) * Real.sinh x) :
    Real.exp (-L) * ∏ i ∈ s, ‖(1 + Complex.exp (Complex.I * θ i) * z i) / (1 + z i)‖
      ≤ Real.exp (-x) := by
  calc
    _ ≤ Real.exp (-L) * ∏ i ∈ s, Real.exp (|θ i| / (2 * Real.sinh x)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Finset.prod_le_prod (fun i _ => norm_nonneg _)
        (fun i hi => (mobius_phase_le hx (hz i hi) (θ i)).trans
          (Real.exp_le_exp.mpr (logAmplification_le hx (θ i))))
    _ = Real.exp (-L) * Real.exp ((∑ i ∈ s, |θ i|) / (2 * Real.sinh x)) := by
      simp only [← Real.exp_sum, div_eq_mul_inv, Finset.sum_mul]
    _ ≤ _ := budgetRadius hx hb

#print axioms one_add_ne_zero_of_norm_lt_one
#print axioms mobius_disk_bound
#print axioms mobius_disk_attained
#print axioms mobius_phase_le
#print axioms incident_product_bound

end RelationalCompatibility
