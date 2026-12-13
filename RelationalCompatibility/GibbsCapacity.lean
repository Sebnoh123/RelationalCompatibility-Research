import RelationalCompatibility.CollectiveCapacity

/-! R29/R33 for strictly increasing energy spectra with nonincreasing
gaps. Energies may have an arbitrary additive origin, removed in the
normalizer. Different modes may have different positive temperatures.
The actual joint states use the full untruncated configuration space. -/
namespace RelationalCompatibility.GibbsCapacity
open Classical CollectiveCapacity
noncomputable section

def raw (E : ℕ → ℝ) (β : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-β*(E n-E 0))

def Z (E : ℕ → ℝ) (β : ℝ) : ℝ := ∑' n, raw E β n

def law (E : ℕ → ℝ) (β : ℝ) (n : ℕ) : ℝ := raw E β n / Z E β

theorem shift_energy (E : ℕ → ℝ)
    (hg : Antitone (fun n => E (n+1)-E n)) (a b : ℕ) :
    E (a+b)-E a ≤ E b-E 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h := hg (show b ≤ a+b by omega)
    change E (a+b+1)-E (a+b) ≤ E (b+1)-E b at h
    change E (a+b+1)-E a ≤ E (b+1)-E 0
    linarith only [ih,h]

theorem raw_pos (E : ℕ → ℝ) (β : ℝ) (n : ℕ) : 0 < raw E β n :=
  Real.exp_pos _

theorem raw_ground (E : ℕ → ℝ) (β : ℝ) : raw E β 0 = 1 := by
  simp [raw]

theorem Z_positive (E : ℕ → ℝ) (β : ℝ) (hs : Summable (raw E β)) :
    0 < Z E β := by
  have h := hs.sum_le_tsum ({0} : Finset ℕ) (fun n _ => (raw_pos E β n).le)
  simp only [Finset.sum_singleton,raw_ground] at h
  change 1 ≤ Z E β at h
  linarith

theorem law_positive (E : ℕ → ℝ) (β : ℝ) (hs : Summable (raw E β)) (n : ℕ) :
    0 < law E β n := div_pos (raw_pos E β n) (Z_positive E β hs)

theorem law_hasSum (E : ℕ → ℝ) (β : ℝ) (hs : Summable (raw E β)) :
    HasSum (law E β) 1 := by
  have h : HasSum (raw E β) (Z E β) := hs.hasSum
  simpa [law,div_eq_mul_inv,(Z_positive E β hs).ne'] using h.mul_right (Z E β)⁻¹

theorem law_ground (E : ℕ → ℝ) (β : ℝ) : law E β 0 = 1/Z E β := by
  simp [law,raw_ground]

theorem law_unique_ground (E : ℕ → ℝ) (β : ℝ) (hβ : 0 < β)
    (he : StrictMono E) (hs : Summable (raw E β)) (n : ℕ) (hn : n ≠ 0) :
    law E β n < law E β 0 := by
  apply div_lt_div_of_pos_right _ (Z_positive E β hs)
  rw [raw_ground]
  apply Real.exp_lt_one_iff.mpr
  have h := he (Nat.pos_of_ne_zero hn)
  nlinarith only [mul_pos hβ (sub_pos.mpr h)]

theorem law_shift_domination (E : ℕ → ℝ) (β : ℝ) (hβ : 0 < β)
    (hg : Antitone (fun n => E (n+1)-E n)) (hs : Summable (raw E β)) (a b : ℕ) :
    law E β a * law E β b ≤ law E β 0 * law E β (a+b) := by
  have h := shift_energy E hg a b
  have hr : raw E β a * raw E β b ≤ raw E β (a+b) := by
    unfold raw
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith only [mul_nonneg hβ.le (show 0 ≤ (E b-E 0)-(E (a+b)-E a) by linarith)]
  unfold law
  rw [raw_ground,div_mul_div_comm,div_mul_div_comm,one_mul]
  exact div_le_div_of_nonneg_right hr (mul_nonneg (Z_positive E β hs).le (Z_positive E β hs).le)

/-- Exact general collective Gibbs capacity. Each partition function is
ground-shifted; when E_v(0)=0 this is the usual Gibbs partition sum. -/
theorem exact_gibbs {k M : ℕ} (hM : 0 < M) (E : Fin (k+1) → ℕ → ℝ)
    (β : Fin (k+1) → ℝ) (hβ : ∀ v, 0 < β v)
    (he : ∀ v, StrictMono (E v))
    (hg : ∀ v, Antitone (fun n => E v (n+1)-E v n))
    (hs : ∀ v, Summable (raw (E v) (β v))) :
    (∃ ψ : Fin M → FixedMarginal.Joint (Fin (k+1) → ℕ),
      Orthonormal ℂ ψ ∧ ∀ i, FixedMarginal.Fixed
        (jointLaw (fun v => law (E v) (β v))) (ψ i)) ↔
      (M:ℝ) ≤ ∏ v, Z (E v) (β v) := by
  have h := exact_capacity (k:=k) hM (fun v => law (E v) (β v))
    (fun v n => law_positive (E v) (β v) (hs v) n)
    (fun v => law_hasSum (E v) (β v) (hs v))
    (fun v n hn => law_unique_ground (E v) (β v) (hβ v) (he v) (hs v) n hn)
    (fun v a b => law_shift_domination (E v) (β v) (hβ v) (hg v) (hs v) a b)
  have hZ : 0 < ∏ v, Z (E v) (β v) :=
    Finset.prod_pos fun v _ => Z_positive (E v) (β v) (hs v)
  have hG : groundMass (fun v => law (E v) (β v)) =
      1/(∏ v, Z (E v) (β v)) := by
    unfold groundMass jointLaw
    simp_rw [law_ground,one_div]
    rw [← Finset.prod_inv_distrib]
  rw [hG,mul_one_div,div_le_iff₀ hZ,one_mul] at h
  exact h

#print axioms shift_energy
#print axioms law_shift_domination
#print axioms exact_gibbs

end
end RelationalCompatibility.GibbsCapacity
