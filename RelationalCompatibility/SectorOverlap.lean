import RelationalCompatibility.SectorState
import RelationalCompatibility.Nonvanishing
import Mathlib.Combinatorics.SimpleGraph.Sum

/-! Control differences are formed before taking absolute values. All record
pairs use the same graph. Writing phases on nonedges has no effect. -/
namespace RelationalCompatibility.Sector
open Classical PhaseGraph ComplexConjugate
noncomputable section

structure Control (V : Type*) where
  localAngle : V → ℝ
  edge : Sym2 V → ℝ

variable {V W : Type*}
def reference (V : Type*) : Control V := ⟨fun _ => 0, fun _ => 0⟩
def relative (a b : Control V) : Control V :=
  ⟨fun v => b.localAngle v - a.localAngle v, fun e => b.edge e - a.edge e⟩
def network (G : SimpleGraph V) (a : Control V) : PhaseGraph V := ⟨G, a.edge⟩
def energy (G : SimpleGraph V) (a : Control V) (s : Finset V) : ℝ :=
  (∑ v ∈ s, a.localAngle v) + ∑ e ∈ s.sym2, (network G a).edgeAngle e

theorem energy_relative (G : SimpleGraph V) (a b : Control V) (s : Finset V) :
    energy G (relative a b) s = energy G b s - energy G a s := by
  have he (e) : (network G (relative a b)).edgeAngle e =
      (network G b).edgeAngle e - (network G a).edgeAngle e := by
    by_cases h : e ∈ G.edgeSet <;> simp [network, edgeAngle, relative, h]
  simp only [energy, he, Finset.sum_sub_distrib]
  simp only [relative, Finset.sum_sub_distrib]
  ring

private theorem phase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  simp [phase, Finset.mul_sum, Complex.exp_sum]

variable [Fintype V]
def record (G : SimpleGraph V) (g : ℝ) (a : Control V) : Joint (Finset V) :=
  state (weight g) (energy G a)

/-- The physical joint inner product, with conjugation on the first record. -/
def overlap (G : SimpleGraph V) (g : ℝ) (a b : Control V) :=
  inner ℂ (record G g a) (record G g b)

theorem overlap_sum {g : ℝ} (hg : g ∈ Set.Icc 0 1) (G : SimpleGraph V) (a b : Control V) :
    overlap G g a b = ∑ s : Finset V, (weight g s : ℂ) * phase (energy G (relative a b) s) := by
  unfold overlap record
  rw [inner_state _ _ _ (weight_nonneg hg)]
  simp_rw [energy_relative]

def activity (g : ℝ) (a : Control V) (v : V) : ℂ :=
  (((1-g)/g : ℝ) : ℂ) * phase (a.localAngle v)

omit [Fintype V] in
private theorem energy_phase (G : SimpleGraph V) (a : Control V) (s : Finset V) :
    phase (energy G a s) =
      (∏ v ∈ s, phase (a.localAngle v)) * ∏ e ∈ s.sym2 with e ∈ G.edgeSet, phase (a.edge e) := by
  rw [energy, phase_add, phase_sum, phase_sum, Finset.prod_filter]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  by_cases h : e ∈ G.edgeSet <;> simp [network, edgeAngle, h, phase]

theorem overlap_partition {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (G : SimpleGraph V) (a b : Control V) :
    overlap G g a b = (g : ℂ)^(Fintype.card V) *
      (network G (relative a b)).partition Finset.univ (activity g (relative a b)) := by
  rw [overlap_sum ⟨hg.le,hg'⟩, partition_eq_subset_sum, Finset.powerset_univ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [weight_odds hg.ne', energy_phase]
  simp only [activity, Finset.prod_mul_distrib, Finset.prod_const, Complex.ofReal_mul,
    Complex.ofReal_pow, network]
  ring

theorem orthogonal_iff {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (G : SimpleGraph V) (a b : Control V) :
    overlap G g a b = 0 ↔
      (network G (relative a b)).partition Finset.univ (activity g (relative a b)) = 0 := by
  rw [overlap_partition hg hg']
  exact mul_eq_zero.trans (or_iff_right (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hg.ne')))

def PairBudget (G : SimpleGraph V) (B : ℝ) (a b : Control V) : Prop :=
  (network G (relative a b)).WithinBudget Finset.univ B

theorem pairBudget_iff (G : SimpleGraph V) (B : ℝ) (a b : Control V) : PairBudget G B a b ↔
    ∀ v, ∑ u ∈ Finset.univ with G.Adj v u, |b.edge s(v,u) - a.edge s(v,u)| ≤ B := by
  unfold PairBudget
  rw [withinBudget_iff_neighbors]; simp [network,relative]

theorem forbidden_pair {g B : ℝ} (hg : 1/2 < g) (hg' : g < 1)
    (hB : B ≤ criticalBudget (-Real.log ((1-g)/g))) (G : SimpleGraph V) (a b : Control V)
    (hp : PairBudget G B a b) : overlap G g a b ≠ 0 := by
  have hg₀ : 0 < g := by linarith
  apply mt (orthogonal_iff hg₀ hg'.le G a b).mp
  apply PhaseGraph.r49_nonvanishing _ hg hg' hp hB
  intro u _
  rw [activity, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (sub_pos.mpr hg') hg₀), phase, Complex.norm_exp_I_mul_ofReal, mul_one]

#print axioms overlap_partition
#print axioms orthogonal_iff
#print axioms pairBudget_iff
#print axioms forbidden_pair
end
end RelationalCompatibility.Sector
