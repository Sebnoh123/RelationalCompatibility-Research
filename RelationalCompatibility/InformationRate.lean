import RelationalCompatibility.SectorCapacity
import Mathlib.Analysis.Subadditive

/-! R58 candidate: an asymptotic coding rate with an exact positivity
threshold. Disjoint graph products preserve every relative budget.
The rate is for the restricted controlled-phase code, not unrestricted
thermal purification capacity. -/
namespace RelationalCompatibility.Sector
open Classical Filter Topology
noncomputable section

private theorem rate_bounded {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (n : ℕ) :
    BddAbove (counts g B n) := by
  refine ⟨⌊(1/g)^n⌋₊,?_⟩
  rintro m ⟨A,rfl,rfl⟩
  exact count_upper hg hg' A

theorem capacity_ge_one {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1)
    (hB : 0 ≤ B) (n : ℕ) : 1 ≤ capacity g B n := by
  exact le_csSup (rate_bounded hg hg' n)
    ⟨trivialBook g hB n,Fintype.card_fin _,Fintype.card_unit⟩

theorem capacity_supermul {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1)
    (hB : 0 ≤ B) (m n : ℕ) :
    capacity g B m * capacity g B n ≤ capacity g B (m+n) := by
  obtain ⟨A,hAv,hAi⟩ := capacity_attained hg hg' hB m
  obtain ⟨C,hCv,hCi⟩ := capacity_attained hg hg' hB n
  apply le_csSup (rate_bounded hg hg' (m+n))
  refine ⟨productBook ⟨hg.le,hg'⟩ A C,?_ ,?_⟩
  · change Fintype.card (A.V ⊕ C.V) = m+n
    rw [Fintype.card_sum,hAv,hCv]
  · change Fintype.card (A.I × C.I) = _
    rw [Fintype.card_prod,hAi,hCi]

def logCapacity (g B : ℝ) (n : ℕ) : ℝ := Real.log (capacity g B n : ℝ)

theorem logCapacity_nonneg {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1)
    (hB : 0 ≤ B) (n : ℕ) : 0 ≤ logCapacity g B n := by
  apply Real.log_nonneg
  exact_mod_cast capacity_ge_one hg hg' hB n

theorem logCapacity_upper {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1)
    (hB : 0 ≤ B) (n : ℕ) :
    logCapacity g B n ≤ (n:ℝ)*Real.log (1/g) := by
  obtain ⟨A,hv,hi⟩ := capacity_attained hg hg' hB n
  have hc : (capacity g B n : ℝ) ≤ (1/g)^n := by
    rw [div_pow,one_pow,le_div_iff₀ (pow_pos hg _)]
    have h := ground_bound ⟨hg.le,hg'⟩ A
    rwa [hi,hv] at h
  have hp : (0:ℝ) < capacity g B n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (capacity_ge_one hg hg' hB n))
  unfold logCapacity
  simpa only [Real.log_pow] using Real.log_le_log hp hc

theorem negLog_subadditive {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1)
    (hB : 0 ≤ B) : Subadditive (fun n => -logCapacity g B n) := by
  intro m n
  have hm : (0:ℝ) < capacity g B m := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (capacity_ge_one hg hg' hB m))
  have hn : (0:ℝ) < capacity g B n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (capacity_ge_one hg hg' hB n))
  have h : (capacity g B m : ℝ)*(capacity g B n : ℝ) ≤ capacity g B (m+n) := by
    exact_mod_cast capacity_supermul hg hg' hB m n
  have hl := Real.log_le_log (mul_pos hm hn) h
  rw [Real.log_mul hm.ne' hn.ne'] at hl
  change -Real.log (capacity g B (m+n):ℝ) ≤
    -Real.log (capacity g B m:ℝ) + -Real.log (capacity g B n:ℝ)
  linarith

private theorem negLog_bddBelow {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1)
    (hB : 0 ≤ B) :
    BddBelow (Set.range fun n : ℕ => -logCapacity g B n / (n:ℝ)) := by
  refine ⟨-Real.log (1/g),?_⟩
  rintro _ ⟨n,rfl⟩
  by_cases hn : n=0
  · subst n
    simp only [Nat.cast_zero,div_zero,neg_nonpos]
    apply Real.log_nonneg
    exact (le_div_iff₀ hg).mpr (by simpa using hg')
  · have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    apply (le_div_iff₀ hn').mpr
    have h := logCapacity_upper hg hg' hB n
    linarith

/-- Natural-log rate. Its proof arguments merely specify the regime. -/
def rateNats (g B : ℝ) (hg : 0 < g) (hg' : g ≤ 1) (hB : 0 ≤ B) : ℝ :=
  -(negLog_subadditive hg hg' hB).lim

def rateBits (g B : ℝ) (hg : 0 < g) (hg' : g ≤ 1) (hB : 0 ≤ B) : ℝ :=
  rateNats g B hg hg' hB / Real.log 2

theorem rateNats_tendsto {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1)
    (hB : 0 ≤ B) :
    Tendsto (fun n : ℕ => logCapacity g B n / (n:ℝ)) atTop
      (𝓝 (rateNats g B hg hg' hB)) := by
  have h := (negLog_subadditive hg hg' hB).tendsto_lim (negLog_bddBelow hg hg' hB)
  simpa [rateNats, neg_div] using h.neg

theorem rateBits_tendsto {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1)
    (hB : 0 ≤ B) :
    Tendsto (fun n : ℕ => logCapacity g B n / (n:ℝ) / Real.log 2) atTop
      (𝓝 (rateBits g B hg hg' hB)) :=
  (rateNats_tendsto hg hg' hB).div_const _

theorem rateNats_ge_block {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1)
    (hB : 0 ≤ B) {n : ℕ} (hn : n ≠ 0) :
    logCapacity g B n / (n:ℝ) ≤ rateNats g B hg hg' hB := by
  have h := (negLog_subadditive hg hg' hB).lim_le_div (negLog_bddBelow hg hg' hB) hn
  unfold rateNats
  simpa [neg_div] using neg_le_neg h

theorem rateNats_upper {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1)
    (hB : 0 ≤ B) : rateNats g B hg hg' hB ≤ Real.log (1/g) := by
  apply le_of_tendsto' (rateNats_tendsto hg hg' hB)
  intro n
  by_cases hn : n=0
  · subst n
    simp only [Nat.cast_zero,div_zero]
    apply Real.log_nonneg
    exact (le_div_iff₀ hg).mpr (by simpa using hg')
  · have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    apply (div_le_iff₀ hn').mpr
    simpa [mul_comm] using logCapacity_upper hg hg' hB n

theorem rateNats_nonneg {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1)
    (hB : 0 ≤ B) : 0 ≤ rateNats g B hg hg' hB := by
  have h := rateNats_ge_block hg hg' hB (n:=1) (by decide)
  have hn := logCapacity_nonneg hg hg' hB 1
  simp at h
  exact hn.trans h

theorem rateNats_positive_iff {g B : ℝ} (hg : 1/2 < g) (hg' : g < 1)
    (hB : 0 ≤ B) :
    0 < rateNats g B (by linarith) hg'.le hB ↔
      criticalBudget (-Real.log ((1-g)/g)) < B := by
  have hg₀ : 0 < g := by linarith
  constructor
  · intro h
    by_contra! hcrit
    have he (n : ℕ) : logCapacity g B n = 0 := by
      simp [logCapacity,capacity_subcritical hg hg' hB n hcrit]
    have ht := rateNats_tendsto hg₀ hg'.le hB
    simp only [he,zero_div] at ht
    have hz : rateNats g B hg₀ hg'.le hB = 0 :=
      tendsto_nhds_unique ht tendsto_const_nhds
    linarith
  · intro hcrit
    obtain ⟨A,hA⟩ := (accessible_iff hg hg' (M:=2) (by decide)).mpr hcrit
    let n := Fintype.card A.V
    have hn : n ≠ 0 := by
      intro he
      have hh := ground_bound ⟨hg₀.le,hg'.le⟩ A
      change Fintype.card A.V = 0 at he
      rw [hA,he,pow_zero] at hh
      norm_num at hh
    have hc : 2 ≤ capacity g B n := by
      apply le_csSup (rate_bounded hg₀ hg'.le n)
      exact ⟨A,rfl,hA⟩
    have hl : 0 < logCapacity g B n := by
      apply Real.log_pos
      exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hc)
    have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact (div_pos hl hn').trans_le (rateNats_ge_block hg₀ hg'.le hB hn)

theorem rateBits_positive_iff {g B : ℝ} (hg : 1/2 < g) (hg' : g < 1)
    (hB : 0 ≤ B) :
    0 < rateBits g B (by linarith) hg'.le hB ↔
      criticalBudget (-Real.log ((1-g)/g)) < B := by
  unfold rateBits
  rw [div_pos_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ)<2))]
  exact rateNats_positive_iff hg hg' hB

#print axioms capacity_supermul
#print axioms rateBits_tendsto
#print axioms rateNats_upper
#print axioms rateBits_positive_iff

end
end RelationalCompatibility.Sector
