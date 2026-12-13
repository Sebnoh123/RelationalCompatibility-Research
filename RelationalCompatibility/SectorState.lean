import RelationalCompatibility.Partition
import RelationalCompatibility.Thermal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite Schmidt-diagonal records. Both subsystems keep *all* configuration
indices; reduced density matrices are computed by tracing out the other side. -/
namespace RelationalCompatibility.Sector
open Classical PhaseGraph ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I]
abbrev Joint (I : Type*) [Fintype I] := EuclideanSpace ℂ (I × I)

def amplitude (p f : I → ℝ) (i : I) : ℂ := (Real.sqrt (p i) : ℂ) * phase (f i)

def state (p f : I → ℝ) : Joint I :=
  WithLp.toLp 2 fun ij => if ij.1 = ij.2 then amplitude p f ij.1 else 0

def marginalA (ψ : Joint I) (i j : I) : ℂ := ∑ k, ψ (i,k) * conj (ψ (j,k))
def marginalB (ψ : Joint I) (i j : I) : ℂ := ∑ k, ψ (k,i) * conj (ψ (k,j))

theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  simp [phase, mul_add, Complex.exp_add]

theorem phase_relative (a b : ℝ) : conj (phase a) * phase b = phase (b-a) := by
  rw [phase, ← Complex.exp_conj, phase, ← Complex.exp_add, phase]
  congr 1
  simp [mul_sub]; ring

omit [Fintype I] in
private theorem amplitude_pair (p f h : I → ℝ) (i : I) (hp : 0 ≤ p i) :
    conj (amplitude p f i) * amplitude p h i = (p i : ℂ) * phase (h i - f i) := by
  have hs : (↑(Real.sqrt (p i)) : ℂ) * ↑(Real.sqrt (p i)) = ↑(p i) := by
    exact_mod_cast Real.mul_self_sqrt hp
  simp only [amplitude, map_mul, Complex.conj_ofReal]
  rw [← phase_relative, ← hs]; ring

theorem inner_state (p f h : I → ℝ) (hp : ∀ i, 0 ≤ p i) :
    inner ℂ (state p f) (state p h) = ∑ i, (p i : ℂ) * phase (h i - f i) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [← amplitude_pair p f h i (hp i)]
  simp [state, apply_ite conj, mul_comm]

/-- In the joint product basis the operation multiplies rows only: it is a
local diagonal unitary (unit phases), not an operation on both subsystems. -/
theorem state_sideA (p f : I → ℝ) (i j : I) :
    state p f (i,j) = phase (f i) * state p (fun _ => 0) (i,j) := by
  by_cases e : i = j <;> simp [state, amplitude, phase, e, mul_comm]

private theorem marginalA_diag (p f : I → ℝ) (hp : ∀ i, 0 ≤ p i) (i j : I) :
    marginalA (state p f) i j = if i = j then (p i : ℂ) else 0 := by
  by_cases e : i = j
  · subst j
    have h := amplitude_pair p f f i (hp i)
    simp [marginalA, state, apply_ite conj, eq_comm, mul_comm, phase] at h ⊢
    exact h
  · rw [if_neg e]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : i = k
    · subst k; simp [state, Ne.symm e]
    · simp [state, h]

theorem both_marginals (p f : I → ℝ) (hp : ∀ i, 0 ≤ p i) (i j : I) :
    marginalA (state p f) i j = (if i = j then (p i : ℂ) else 0) ∧
    marginalB (state p f) i j = (if i = j then (p i : ℂ) else 0) := by
  have symm (u v : I) : state p f (u,v) = state p f (v,u) := by
    by_cases e : u = v <;> simp [state, e, Ne.symm]
  refine ⟨marginalA_diag p f hp i j, ?_⟩
  rw [← marginalA_diag p f hp i j]
  exact Finset.sum_congr rfl fun k _ => by rw [symm k i, symm k j]

variable {V : Type*} [Fintype V]

/-- Probability of the *particular* excited subset s, not the binomial mass
of its cardinality. The empty configuration is the joint ground sector. -/
def weight (g : ℝ) (s : Finset V) : ℝ :=
  (1-g)^s.card * g^(Fintype.card V - s.card)

theorem weight_nonneg {g : ℝ} (hg : g ∈ Set.Icc 0 1) (s : Finset V) : 0 ≤ weight g s :=
  mul_nonneg (pow_nonneg (sub_nonneg.mpr hg.2) _) (pow_nonneg hg.1 _)

theorem weight_sum (g : ℝ) : ∑ s : Finset V, weight g s = 1 := by
  simpa [weight] using Fintype.sum_pow_mul_eq_add_pow V (1-g) g

theorem weight_odds {g : ℝ} (hg : g ≠ 0) (s : Finset V) :
    weight g s = g^(Fintype.card V) * ((1-g)/g)^s.card := by
  have h := Nat.sub_add_cancel (Finset.card_le_univ s)
  unfold weight
  conv_rhs => lhs; rw [← h, pow_add]
  rw [div_pow]; field_simp

theorem state_normalized {g : ℝ} (hg : g ∈ Set.Icc 0 1) (f : Finset V → ℝ) :
    inner ℂ (state (weight g) f) (state (weight g) f) = 1 := by
  rw [inner_state _ _ _ (weight_nonneg hg)]
  simpa [phase] using (show (∑ s : Finset V, (weight g s : ℂ)) = 1 by exact_mod_cast weight_sum (V:=V) g)

#print axioms inner_state
#print axioms state_sideA
#print axioms both_marginals
#print axioms weight_sum
#print axioms state_normalized
end
end RelationalCompatibility.Sector
