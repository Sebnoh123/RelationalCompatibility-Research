import RelationalCompatibility.CountableProduct
import RelationalCompatibility.Nonvanishing

/-! R51 operational lower bound. Unlike nonvanishing alone, this supplies
a strictly positive finite-size lower bound on the overlap amplitude.
The physical measurement interpretation is recorded separately. -/
namespace RelationalCompatibility
open Classical PhaseGraph
noncomputable section

namespace PhaseGraph
variable {V : Type*} [DecidableEq V] (G : PhaseGraph V)

theorem partition_norm_lower (s : Finset V) {L x : ℝ} (hx : 0 < x)
    (hb : G.WithinBudget s (2*(L-x)*Real.sinh x)) (z : V → ℂ)
    (hz : ∀ u ∈ s, ‖z u‖ = Real.exp (-L)) :
    (1-Real.exp (-x))^s.card ≤ ‖G.partition s z‖ := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | ⟨v,hv⟩
    · simp [h]
    · have hctrl := G.controlled_of_budget s hx hb z hz
      obtain ⟨hd,hR⟩ := hctrl.2 v hv
      let R := G.conditionalRatio s z v hd
      have htri : 1 ≤ ‖1+R‖+‖R‖ := by
        calc
          (1:ℝ) = ‖(1:ℂ)‖ := by simp
          _ = ‖(1+R)+(-R)‖ := by simp
          _ ≤ _ := by simpa only [norm_neg] using norm_add_le (1+R) (-R)
      have hr : 1-Real.exp (-x) ≤ ‖1+R‖ := by
        change ‖R‖ ≤ Real.exp (-x) at hR
        linarith only [hR,htri]
      have hpos : 0 ≤ 1-Real.exp (-x) :=
        sub_nonneg.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)).le
      have hsmall := ih (s.erase v) (Finset.erase_ssubset hv) (hb.erase G v)
        (fun u hu => hz u (Finset.erase_subset v s hu))
      have hs : s.card = (s.erase v).card+1 := by
        rw [Finset.card_erase_of_mem hv]
        have := Finset.card_pos.mpr ⟨v,hv⟩
        omega
      rw [G.partition_factor hv z hd,norm_mul]
      change (1-Real.exp (-x))^s.card ≤ ‖1+R‖ * ‖G.partition (s.erase v) z‖
      rw [hs,pow_succ']
      exact mul_le_mul hr hsmall (by positivity) (norm_nonneg _)

end PhaseGraph

namespace Sector
variable {V : Type*} [Fintype V]

theorem overlap_norm_lower {g B x : ℝ} (hg : 1/2<g) (hg' : g<1)
    (hx : 0<x) (hcap : B ≤ 2*((-Real.log ((1-g)/g))-x)*Real.sinh x)
    (G : SimpleGraph V) (a b : Control V) (hp : PairBudget G B a b) :
    (g*(1-Real.exp (-x)))^(Fintype.card V) ≤ ‖overlap G g a b‖ := by
  have hg₀ : 0<g := by linarith
  have hq : 0<(1-g)/g := div_pos (sub_pos.mpr hg') hg₀
  let L := -Real.log ((1-g)/g)
  have hz (u : V) (_ : u ∈ Finset.univ) : ‖activity g (relative a b) u‖=Real.exp (-L) := by
    rw [activity,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hq,phase,Complex.norm_exp_I_mul_ofReal,mul_one]
    simp [L,Real.exp_log hq]
  have hb : (network G (relative a b)).WithinBudget Finset.univ (2*(L-x)*Real.sinh x) :=
    fun v hv => (hp v hv).trans hcap
  have h := (network G (relative a b)).partition_norm_lower Finset.univ hx hb
    (activity g (relative a b)) hz
  rw [overlap_partition hg₀ hg'.le,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hg₀,mul_pow]
  exact mul_le_mul_of_nonneg_left (by simpa using h) (by positivity)

end Sector
#print axioms PhaseGraph.partition_norm_lower
#print axioms Sector.overlap_norm_lower
end
end RelationalCompatibility
