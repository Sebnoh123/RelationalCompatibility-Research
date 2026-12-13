import RelationalCompatibility.DegreeLinearLower
import RelationalCompatibility.BranchingQuantitative
import RelationalCompatibility.TreeSize

/-! R57: explicit two-sided bounded additive error. The minimum is over
positive integer degree caps for arbitrary finite cancelling graphs. A cap
zero cannot cancel by the R49 zero-budget obstruction; see R56. -/
namespace RelationalCompatibility.SharpDegree
open Classical PhaseGraph DegreeObstruction ResidualDegree
noncomputable section

def successfulCaps (L B : ℝ) : Set ℕ :=
  {D | 0 < D ∧ ∃ (W : Type) (s : Finset W) (G : PhaseGraph W) (z : W → ℂ),
    DegreeLE G s D ∧ (∀ u ∈ s, ‖z u‖ = Real.exp (-L)) ∧
      G.WithinBudget s B ∧ G.partition s z = 0}

def minimumCap (L B : ℝ) : ℕ := sInf (successfulCaps L B)

theorem critical_pos {L : ℝ} (hL : 0 < L) : 0 < criticalBudget L := by
  obtain ⟨x,hx,_,he,_⟩ := criticalBudget_attained hL
  rw [he]
  exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx.2)) (Real.sinh_pos_iff.mpr hx.1)

def upperConstant (L : ℝ) : ℝ :=
  ((criticalBudget L+1)^3/16+4*criticalBudget L*L^2*Real.cosh L+1)/criticalBudget L

/-- An explicit finite tree at a degree within a fixed additive constant
of C/ε. The tree has order 1+d+...+d^n. -/
theorem upper_witness {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (d n : ℕ) (T : TreeWitness.Rooted),
      0 < d ∧ (d:ℝ)+1 < criticalBudget L/ε+upperConstant L+3 ∧
      TreeWitness.Built d n T ∧
      Fintype.card T.V = TreeWitness.order d n ∧
      DegreeLE T.net Finset.univ (d+1) ∧
      (∀ v, ‖T.activity v‖=Real.exp (-L)) ∧
      T.net.WithinBudget Finset.univ (criticalBudget L+ε) ∧
      T.net.partition Finset.univ T.activity=0 := by
  let C := criticalBudget L
  let B := C+ε
  let K := upperConstant L
  have hC : 0 < C := critical_pos hL
  have hB : 0 < B := by dsimp [B]; linarith
  have hK : 0 < K := by
    unfold K upperConstant
    change 0 < ((C+1)^3/16+4*C*L^2*Real.cosh L+1)/C
    positivity
  let d : ℕ := ⌈B/ε+K⌉₊
  let D : ℝ := (d:ℝ)+1
  have hceil : B/ε+K ≤ (d:ℝ) := Nat.le_ceil _
  have hceil' : (d:ℝ)<B/ε+K+1 := Nat.ceil_lt_add_one (by positivity)
  have hd : 0<d := by
    by_contra! h
    have hz : d=0 := Nat.eq_zero_of_le_zero h
    rw [hz,Nat.cast_zero] at hceil
    linarith only [hceil,hK,div_pos hB hε]
  have hD : 0<D := by dsimp [D]; positivity
  have hDge : B/ε+K ≤ D := by dsimp [D]; linarith
  have hBD : B ≤ ε*D := by
    have h := (div_le_iff₀ hε).mp (show B/ε ≤ D by linarith)
    linarith only [h]
  have hDK : K*B ≤ (ε-B/D)*D^2 := by
    have h := mul_le_mul_of_nonneg_right hDge hε.le
    have h' : K*ε ≤ ε*D-B := by
      have he : B/ε*ε=B := div_mul_cancel₀ _ hε.ne'
      rw [add_mul,he] at h
      linarith only [h]
    calc
      _ ≤ K*(ε*D) := mul_le_mul_of_nonneg_left hBD hK.le
      _ ≤ (ε*D-B)*D := by
        have h'' := mul_le_mul_of_nonneg_right h' hD.le
        nlinarith only [h'']
      _ = _ := by field_simp [hD.ne'] <;> ring
  have hKC : K*C=((C+1)^3/16+4*C*L^2*Real.cosh L+1) := by
    change ((C+1)^3/16+4*C*L^2*Real.cosh L+1)/C*C=_
    exact div_mul_cancel₀ _ hC.ne'
  have hB3 : B^3 ≤ (C+1)^3 := pow_le_pow_left₀ hB.le (by dsimp [B]; linarith) 3
  have hKB : K*C ≤ K*B := mul_le_mul_of_nonneg_left (by dsimp [B]; linarith) hK.le
  have hslack : B^3/16+4*C*L^2*Real.cosh L < (B-C-B/D)*D^2 := by
    have he : B-C=ε := by dsimp [B]; ring
    rw [he]
    linarith only [hKC,hB3,hKB,hDK]
  have hhalf : B/(2*D) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0<2*D)).mpr
    have h := mul_le_mul_of_nonneg_right hε1 hD.le
    linarith only [h,hBD,hD]
  let t := B/D
  have ht : t ∈ Set.Icc 0 Real.pi := by
    refine ⟨div_nonneg hB.le hD.le,?_⟩
    have hh : t≤2 := by
      apply (div_le_iff₀ hD).mpr
      have h := (div_le_iff₀ (by positivity : 0<2*D)).mp hhalf
      linarith only [h]
    exact hh.trans Real.two_le_pi
  have hg := Branching.gap_of_slack hL hB hd hhalf hslack
  obtain ⟨δ,hδ,hstep⟩ := Branching.decrement_of_gap hL hd hg
  obtain ⟨n,T,hbuilt,hsize,hdeg,hmag,hbudget,hzero⟩ :=
    TreeWitness.quantitative_tree hL ht hδ hstep
  have htB : D*t=B := by dsimp [t]; field_simp
  change T.net.WithinBudget Finset.univ (D*t) at hbudget
  rw [htB] at hbudget
  have hBdiv : B/ε=C/ε+1 := by
    dsimp [B]
    rw [add_div,div_self hε.ne']
  refine ⟨d,n,T,hd,?_,hbuilt,hsize,hdeg,hmag,hbudget,hzero⟩
  change (d:ℝ)+1<C/ε+K+3
  linarith only [hceil',hBdiv]

/-- Explicit sandwich. Its extra smallness condition follows for fixed
L,x as ε→0+, because its left side tends to zero and right side is positive.
This statement deliberately exposes the condition rather than hide it
in big-O notation. -/
theorem degree_sandwich {L x ε : ℝ} (hL : 0<L) (hx : x+Real.tanh x=L)
    (hε : 0<ε) (hε1 : ε≤1)
    (hsmall : 3*ε*(3*kappa x*(criticalBudget L+ε))^2 ≤
      Real.sinh x*(L-x)^3) :
    (criticalBudget L+ε)/ε-4*kappa x*(criticalBudget L+ε) <
      (minimumCap L (criticalBudget L+ε):ℝ) ∧
    (minimumCap L (criticalBudget L+ε):ℝ) <
      criticalBudget L/ε+upperConstant L+3 := by
  obtain ⟨d,n,T,hd,hupper,_,_,hdeg,hmag,hb,hz⟩ := upper_witness hL hε hε1
  have hm : d+1 ∈ successfulCaps L (criticalBudget L+ε) :=
    ⟨by omega,T.V,Finset.univ,T.net,T.activity,hdeg,fun v _ => hmag v,hb,hz⟩
  have hne : (successfulCaps L (criticalBudget L+ε)).Nonempty := ⟨d+1,hm⟩
  have hmin : minimumCap L (criticalBudget L+ε) ∈ successfulCaps L (criticalBudget L+ε) :=
    Nat.sInf_mem hne
  obtain ⟨hd',W,s,G,z,hdeg',hmag',hb',hz'⟩ := hmin
  refine ⟨linear_degree_lower G hL hx hε hd' hdeg' hb' hsmall z hmag' hz',?_⟩
  have hle : minimumCap L (criticalBudget L+ε) ≤ d+1 := Nat.sInf_le hm
  have hle' : (minimumCap L (criticalBudget L+ε):ℝ) ≤ (d:ℝ)+1 := by exact_mod_cast hle
  exact hle'.trans_lt hupper

#print axioms upper_witness
#print axioms degree_sandwich

end
end RelationalCompatibility.SharpDegree
