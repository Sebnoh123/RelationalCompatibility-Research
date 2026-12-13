import RelationalCompatibility.SectorOverlap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! R52 countable Schmidt lift, first stage. The law is summable, not
truncated. The fibre mass assumption is explicit; deriving it for the
independent countable product Gibbs law is a separate obligation. -/

namespace RelationalCompatibility.CountableSchmidt
open Classical ComplexConjugate PhaseGraph
noncomputable section

variable {I S : Type*}

private def diagonal {A : Type*} [Zero A] (f : I → A) (ij : I × I) : A :=
  if ij.1 = ij.2 then f ij.1 else 0

private theorem diagonal_hasSum {A : Type*} [AddCommMonoid A] [TopologicalSpace A]
    {f : I → A} {a : A} (h : HasSum f a) : HasSum (diagonal f) a := by
  let e : I → I × I := fun i => (i,i)
  have he : Function.Injective e := fun _ _ h => congrArg Prod.fst h
  have hoff : ∀ x ∉ Set.range e, diagonal f x = 0 := by
    rintro ⟨i,j⟩ hx
    have hn : i ≠ j := by
      intro h
      subst j
      exact hx ⟨i,rfl⟩
    simp [diagonal, hn]
  exact (he.hasSum_iff hoff).mp (by simpa [Function.comp_def, e, diagonal] using h)

/-- The genuine joint square-summable space, with both basis indices retained. -/
abbrev Joint (I : Type*) := lp (fun _ : I × I => ℂ) 2

private theorem amplitude_sq (p f : I → ℝ) (hp : ∀ i, 0 ≤ p i) (i : I) :
    ‖Sector.amplitude p f i‖ ^ 2 = p i := by
  rw [Sector.amplitude, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), phase, Complex.norm_exp_I_mul_ofReal,
    mul_one, Real.sq_sqrt (hp i)]

private theorem diagonal_sq (p f : I → ℝ) (hp : ∀ i, 0 ≤ p i) (ij : I × I) :
    ‖diagonal (Sector.amplitude p f) ij‖ ^ 2 = diagonal p ij := by
  rcases ij with ⟨i,j⟩
  by_cases e : i = j <;> simp [diagonal, e, amplitude_sq p f hp]

def state (p f : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : Summable p) : Joint I :=
  ⟨diagonal (Sector.amplitude p f), by
    apply memℓp_gen
    have htwo : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
    simp only [htwo, Real.rpow_natCast, diagonal_sq p f hp]
    exact (diagonal_hasSum hs.hasSum).summable⟩

private theorem state_apply (p f : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (ij : I × I) : state p f hp hs ij = diagonal (Sector.amplitude p f) ij := rfl

private theorem amplitude_pair (p f h : I → ℝ) (i : I) (hp : 0 ≤ p i) :
    conj (Sector.amplitude p f i) * Sector.amplitude p h i =
      (p i : ℂ) * phase (h i - f i) := by
  have hs : (↑(Real.sqrt (p i)) : ℂ) * ↑(Real.sqrt (p i)) = ↑(p i) := by
    exact_mod_cast Real.mul_self_sqrt hp
  simp only [Sector.amplitude, map_mul, Complex.conj_ofReal]
  rw [← Sector.phase_relative, ← hs]
  ring

theorem inner_state (p f h : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : Summable p) :
    inner ℂ (state p f hp hs) (state p h hp hs) =
      ∑' i, (p i : ℂ) * phase (h i - f i) := by
  let v : I → ℂ := fun i => (p i : ℂ) * phase (h i - f i)
  have hv : Summable v := hs.of_norm_bounded fun i => by
    change ‖(p i : ℂ) * phase (h i - f i)‖ ≤ p i
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i),
      phase, Complex.norm_exp_I_mul_ofReal, mul_one]
  have hd := diagonal_hasSum hv.hasSum
  rw [lp.inner_eq_tsum, ← hd.tsum_eq]
  apply tsum_congr
  rintro ⟨i,j⟩
  by_cases e : i = j
  · subst j
    simp only [RCLike.inner_apply', state_apply, diagonal, if_pos rfl, v]
    exact amplitude_pair p f h i (hp i)
  · simp [RCLike.inner_apply', state_apply, diagonal, e]

theorem normalized (p f : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) :
    inner ℂ (state p f hp hs.summable) (state p f hp hs.summable) = 1 := by
  rw [inner_state]
  have hz : phase 0 = 1 := by simp [phase]
  simp only [sub_self, hz, mul_one]
  rw [← Complex.ofReal_tsum, hs.tsum_eq, Complex.ofReal_one]

def marginalA (ψ : Joint I) (i j : I) : ℂ := ∑' k, ψ (i,k) * conj (ψ (j,k))
def marginalB (ψ : Joint I) (i j : I) : ℂ := ∑' k, ψ (k,i) * conj (ψ (k,j))

private theorem marginalA_diag (p f : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (i j : I) : marginalA (state p f hp hs) i j = if i = j then (p i : ℂ) else 0 := by
  by_cases e : i = j
  · subst j
    rw [if_pos rfl, marginalA]
    have hsum : HasSum (fun k => state p f hp hs (i,k) *
        conj (state p f hp hs (i,k)))
        (state p f hp hs (i,i) * conj (state p f hp hs (i,i))) := by
      apply hasSum_single i
      intro k hk
      simp [state_apply, diagonal, Ne.symm hk]
    rw [hsum.tsum_eq]
    have hd : state p f hp hs (i,i) = Sector.amplitude p f i := by
      simp [state_apply, diagonal]
    rw [hd, mul_comm, amplitude_pair p f f i (hp i)]
    simp [phase]
  · rw [if_neg e, marginalA]
    have hzero : (fun k => state p f hp hs (i,k) *
        conj (state p f hp hs (j,k))) = fun _ => 0 := by
      funext k
      by_cases h : i = k
      · subst k
        simp [state_apply, diagonal, Ne.symm e]
      · simp [state_apply, diagonal, h]
    rw [hzero, tsum_zero]

theorem both_marginals (p f : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (i j : I) :
    marginalA (state p f hp hs) i j = (if i = j then (p i : ℂ) else 0) ∧
    marginalB (state p f hp hs) i j = (if i = j then (p i : ℂ) else 0) := by
  have symm (u v : I) : state p f hp hs (u,v) = state p f hp hs (v,u) := by
    by_cases e : u = v
    · subst v; rfl
    · simp [state_apply, diagonal, e, Ne.symm e]
  refine ⟨marginalA_diag p f hp hs i j, ?_⟩
  rw [← marginalA_diag p f hp hs i j]
  unfold marginalA marginalB
  exact tsum_congr fun k => by rw [symm k i, symm k j]

/-- Summation over the exact fibres of a finite sector map, justified by
absolute convergence. No convergence or mass is inferred from a bare tsum. -/
theorem grouped_phase_sum [Fintype S] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : Summable p) (classify : I → S) (m : S → ℝ) (F : S → ℝ)
    (hm : ∀ s, (∑' i : {i : I // classify i = s}, p i.val) = m s) :
    (∑' i, (p i : ℂ) * phase (F (classify i))) =
      ∑ s, (m s : ℂ) * phase (F s) := by
  let v : I → ℂ := fun i => (p i : ℂ) * phase (F (classify i))
  have hv : Summable v := hs.of_norm_bounded fun i => by
    simp [v, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i),
      phase, Complex.norm_exp_I_mul_ofReal]
  have hgroup := (hv.hasSum.tsum_fiberwise classify).tsum_eq
  rw [tsum_fintype] at hgroup
  change (∑' i, v i) = _
  rw [← hgroup]
  apply Finset.sum_congr rfl
  intro s _
  change (∑' i : {i : I // classify i = s}, v i.val) = _
  calc
    _ = ∑' i : {i : I // classify i = s}, (p i.val : ℂ) * phase (F s) := by
      apply tsum_congr
      intro i
      simp only [v, i.property]
    _ = _ := by rw [tsum_mul_right, ← Complex.ofReal_tsum, hm s]

/-- Lift the actual finite-sector graph overlap to any summable Schmidt law
whose sector masses are the verified Bernoulli weights. -/
theorem overlap_lift {V : Type*} [Fintype V] (G : SimpleGraph V) (g : ℝ)
    (hg : g ∈ Set.Icc 0 1) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : Summable p)
    (classify : I → Finset V)
    (hm : ∀ s, (∑' i : {i : I // classify i = s}, p i.val) = Sector.weight g s)
    (a b : Sector.Control V) :
    inner ℂ (state p (fun i => Sector.energy G a (classify i)) hp hs)
      (state p (fun i => Sector.energy G b (classify i)) hp hs) =
      Sector.overlap G g a b := by
  rw [inner_state, Sector.overlap_sum hg]
  simp_rw [← Sector.energy_relative]
  exact grouped_phase_sum p hp hs classify (Sector.weight g)
    (Sector.energy G (Sector.relative a b)) hm

#print axioms inner_state
#print axioms normalized
#print axioms both_marginals
#print axioms grouped_phase_sum
#print axioms overlap_lift

end
end RelationalCompatibility.CountableSchmidt
