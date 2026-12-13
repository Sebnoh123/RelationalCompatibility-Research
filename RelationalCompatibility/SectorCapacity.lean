import RelationalCompatibility.SectorCode
import Mathlib.Data.Nat.Log

/-! Fixed-size and scalable accessibility for the finite two-sector protocol.
This maximum ranges over graph-controlled labels, not arbitrary purifications. -/
namespace RelationalCompatibility.Sector
open Classical
noncomputable section

def counts (g B : ℝ) (N : ℕ) : Set ℕ :=
  {M | ∃ A : Book g B, Fintype.card A.V = N ∧ Fintype.card A.I = M}

def capacity (g B : ℝ) (N : ℕ) := sSup (counts g B N)

theorem count_upper {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (A : Book g B) :
    Fintype.card A.I ≤ ⌊(1/g)^(Fintype.card A.V)⌋₊ := by
  apply Nat.le_floor
  rw [div_pow, one_pow, le_div_iff₀ (pow_pos hg _)]
  exact ground_bound ⟨hg.le,hg'⟩ A

theorem count_log_necessary {g B : ℝ} (hg : 0 < g) (hg' : g < 1) (A : Book g B) :
    ⌈Real.log (Fintype.card A.I) / Real.log (1/g)⌉₊ ≤ Fintype.card A.V := by
  have hbase : 1 < 1/g := (lt_div_iff₀ hg).mpr (by linarith)
  have hpos : 0 < Fintype.card A.I := Fintype.card_pos_iff.mpr ⟨A.base⟩
  have h := ground_bound ⟨hg.le,hg'.le⟩ A
  have h' : (Fintype.card A.I : ℝ) ≤ (1/g)^(Fintype.card A.V) := by
    rw [div_pow, one_pow, le_div_iff₀ (pow_pos hg _)]; exact h
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (Real.log_pos hbase)).mpr
  simpa only [Real.log_pow] using Real.log_le_log (by exact_mod_cast hpos) h'

private theorem bounded {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (N : ℕ) :
    BddAbove (counts g B N) := by
  refine ⟨⌊(1/g)^N⌋₊, ?_⟩
  rintro n ⟨A, rfl, rfl⟩
  exact count_upper hg hg' A

private theorem one_mem (g : ℝ) {B : ℝ} (hb : 0 ≤ B) (N : ℕ) : 1 ∈ counts g B N :=
  ⟨trivialBook g hb N, Fintype.card_fin _, Fintype.card_unit⟩

theorem capacity_attained {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (hb : 0 ≤ B) (N : ℕ) :
    capacity g B N ∈ counts g B N :=
  Nat.sSup_mem ⟨1,one_mem g hb N⟩ (bounded hg hg' N)

theorem capacity_upper {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (hb : 0 ≤ B) (N : ℕ) :
    capacity g B N ≤ ⌊(1/g)^N⌋₊ := by
  obtain ⟨A,hv,hi⟩ := capacity_attained hg hg' hb N
  rw [← hi, ← hv]
  exact count_upper hg hg' A

theorem capacity_subcritical {g B : ℝ} (hg : 1/2 < g) (hg' : g < 1) (hb : 0 ≤ B) (N : ℕ)
    (hcrit : B ≤ criticalBudget (-Real.log ((1-g)/g))) : capacity g B N = 1 := by
  have hg₀ : 0 < g := by linarith
  have hone := le_csSup (bounded hg₀ hg'.le N) (one_mem g hb N)
  change 1 ≤ capacity g B N at hone
  by_contra! h
  have hM : 2 ≤ capacity g B N := by omega
  obtain ⟨A,_,hi⟩ := capacity_attained hg₀ hg'.le hb N
  exact hcrit.not_gt ((accessible_iff hg hg' hM).mp ⟨A,hi⟩)

theorem capacity_lower {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (hb : 0 ≤ B) (bit : Book g B)
    (hbit : Fintype.card bit.I = 2) (N : ℕ) :
    2^(N/Fintype.card bit.V) ≤ capacity g B N := by
  obtain ⟨A,hv,hi⟩ := finite_lower ⟨hg.le,hg'⟩ hb bit hbit N
  exact le_csSup (bounded hg hg' N) ⟨A,hv,hi⟩

theorem sufficient_order {g B : ℝ} (hg : g ∈ Set.Icc 0 1) (hb : 0 ≤ B) (bit : Book g B)
    (hbit : Fintype.card bit.I = 2) (M : ℕ) (hM : 0 < M) :
    ∃ C : Book g B, Fintype.card C.V = Nat.clog 2 M * Fintype.card bit.V ∧ Fintype.card C.I = M := by
  let A := copies hg hb bit (Nat.clog 2 M)
  obtain ⟨hv,hi⟩ := copies_card hg hb bit (Nat.clog 2 M)
  have h : M ≤ Fintype.card A.I := by
    change M ≤ Fintype.card (copies _ _ _ _).I
    rw [hi,hbit]; exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  exact ⟨restrictBook A M hM h, hv, Fintype.card_fin _⟩

#print axioms capacity_attained
#print axioms capacity_subcritical
#print axioms capacity_lower
#print axioms count_log_necessary
#print axioms sufficient_order
end
end RelationalCompatibility.Sector
