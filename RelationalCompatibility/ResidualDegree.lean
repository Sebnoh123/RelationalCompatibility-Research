import RelationalCompatibility.DegreeObstruction

/-! R57: sharpen the R49 invariant by preserving the actual residual
incident load after a deletion. This module targets the finite-degree
obstruction, not yet the matching bounded-error degree asymptotic. -/
namespace RelationalCompatibility.ResidualDegree
open Classical PhaseGraph DegreeObstruction
noncomputable section

/-- Supporting line for t/(2(c+k*t)). The unused degree slots are
accounted for by the nonnegative intercept. -/
theorem sum_rational_le {ι : Type*} (s : Finset ι) (y : ι → ℝ)
    {c k b : ℝ} {d : ℕ} (hc : 0 < c) (hk : 0 ≤ k) (hb : 0 ≤ b)
    (hd : 0 < d) (hcard : s.card ≤ d) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hs : ∑ i ∈ s, y i ≤ b) :
    (∑ i ∈ s, y i / (2*(c+k*y i))) ≤ b/(2*(c+k*(b/d))) := by
  let m := b/(d:ℝ)
  let C := c+k*m
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hm : 0 ≤ m := div_nonneg hb hd'.le
  have hC : 0 < C := by dsimp [C]; positivity
  have hline (i) (hi : i ∈ s) :
      2*C^2*(y i/(2*(c+k*y i))) ≤ c*y i+k*m^2 := by
    have hden : 0 < c+k*y i := add_pos_of_pos_of_nonneg hc (mul_nonneg hk (hy i hi))
    calc
      _ = C^2*y i/(c+k*y i) := by field_simp [hden.ne'] <;> ring
      _ ≤ _ := by
        apply (div_le_iff₀ hden).mpr
        have hsq : 0 ≤ c*k*(y i-m)^2 := by positivity
        have he : (c*y i+k*m^2)*(c+k*y i)-C^2*y i =
            c*k*(y i-m)^2 := by dsimp [C]; ring
        linarith
  have hsum := Finset.sum_le_sum hline
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hp := mul_le_mul_of_nonneg_right
    (show (s.card:ℝ) ≤ d by exact_mod_cast hcard) (by positivity : 0 ≤ k*m^2)
  have he : (d:ℝ)*m = b := by dsimp [m]; field_simp
  have heq : c*b+(d:ℝ)*(k*m^2)=b*C := by
    calc
      _ = c*b+((d:ℝ)*m)*k*m := by ring
      _ = _ := by rw [he]; dsimp [C]; ring
  have htotal : 2*C^2*(∑ i ∈ s, y i/(2*(c+k*y i))) ≤ b*C :=
    hsum.trans ((add_le_add (mul_le_mul_of_nonneg_left hs hc.le) hp).trans_eq heq)
  have hlast : (∑ i ∈ s, y i/(2*(c+k*y i)))*(2*C)*C ≤ b*C := by
    convert htotal using 1 <;> ring
  apply (le_div_iff₀ (by positivity : 0 < 2*C)).mpr
  exact (mul_le_mul_iff_right₀ hC).mp (by simpa [mul_comm] using hlast)

/-- The budget-sensitive radius remains invariant even at equality. -/
theorem rational_budget {c k α a b B : ℝ} {d : ℕ}
    (hc : 0 < c) (hk : 0 ≤ k) (hα : 0 ≤ α)
    (hb : 0 ≤ b) (hbB : b ≤ B) (hd : 0 < d)
    (hslope : 2*α*(c+k*(B/d))^2 ≤ c)
    (hcap : B ≤ 2*a*(c+k*(B/d))) :
    b/(2*(c+k*(b/d))) ≤ a-α*(B-b) := by
  let X := c+k*(B/d)
  let Y := c+k*(b/d)
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have hB : 0 ≤ B := hb.trans hbB
  have hX : 0 < X := by dsimp [X]; positivity
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hYX : Y ≤ X := by
    dsimp [Y,X]
    gcongr
  have hden : 0 < 2*X*Y := by positivity
  have hprod : 2*X*Y ≤ 2*X^2 := by
    rw [pow_two]
    nlinarith only [mul_le_mul_of_nonneg_left hYX (show 0 ≤ 2*X by positivity)]
  have hs : α*(2*X*Y) ≤ c := by
    have h := mul_le_mul_of_nonneg_left hprod hα
    change 2*α*X^2 ≤ c at hslope
    nlinarith only [h,hslope]
  have hgap : α*(B-b) ≤ c*(B-b)/(2*X*Y) := by
    apply (le_div_iff₀ hden).mpr
    have h := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hbB)
    nlinarith only [h]
  have heq : B/(2*X)-b/(2*Y)=c*(B-b)/(2*X*Y) := by
    dsimp [X,Y]
    field_simp [hD.ne', show c+k*(B/d) ≠ 0 from hX.ne',
      show c+k*(b/d) ≠ 0 from hY.ne']
    <;> ring
  have ha : B/(2*X) ≤ a := by
    apply (div_le_iff₀ (by positivity : 0 < 2*X)).mpr
    change B ≤ 2*a*X at hcap
    linarith only [hcap]
  change b/(2*Y) ≤ a-α*(B-b)
  linarith only [heq,hgap,ha]

private theorem sinh_increment {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    Real.sinh x + Real.cosh x*t ≤ Real.sinh (x+t) := by
  rw [Real.sinh_add]
  have hc : 1 ≤ Real.cosh t := by
    have h := Real.cosh_le_cosh.mpr (show |(0:ℝ)| ≤ |t| by simp)
    simpa using h
  have hs := Real.self_le_sinh_iff.mpr ht
  have h₁ := mul_le_mul_of_nonneg_left hc (Real.sinh_pos_iff.mpr hx).le
  have h₂ := mul_le_mul_of_nonneg_left hs (Real.cosh_pos x).le
  linarith only [h₁,h₂]

private theorem local_factor {x α : ℝ} (hx : 0 < x) (hα : 0 ≤ α)
    (θ : ℝ) (m : ℂ) (hm : ‖m‖ ≤ Real.exp (-(x+α*|θ|))) :
    ‖(1+phase θ*m)/(1+m)‖ ≤
      Real.exp (|θ|/(2*(Real.sinh x+α*Real.cosh x*|θ|))) := by
  have ht : 0 ≤ α*|θ| := mul_nonneg hα (abs_nonneg _)
  have hx' : 0 < x+α*|θ| := by linarith
  have hc : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have hcosh := Real.cosh_pos x
  have hden : 0 < 2*(Real.sinh x+α*Real.cosh x*|θ|) := by positivity
  have hh := sinh_increment hx ht
  calc
    _ ≤ Real.exp (Real.arsinh (|Real.sin (θ/2)|/Real.sinh (x+α*|θ|))) :=
      mobius_phase_le hx' hm θ
    _ ≤ Real.exp (|θ|/(2*Real.sinh (x+α*|θ|))) :=
      Real.exp_le_exp.mpr (logAmplification_le hx' θ)
    _ ≤ _ := Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (abs_nonneg _) hden (by linarith only [hh]))

variable {V : Type*} [DecidableEq V] (G : PhaseGraph V)

def load (s : Finset V) (v : V) : ℝ :=
  ∑ u ∈ s, |G.edgeAngle s(v,u)|

theorem load_nonneg (s : Finset V) (v : V) : 0 ≤ load G s v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem load_erase_add {s : Finset V} {v : V} (hv : v ∈ s) (u : V) :
    load G (s.erase v) u+|G.edgeAngle s(v,u)|=load G s u := by
  unfold load
  rw [Sym2.eq_swap (a:=v) (b:=u)]
  exact Finset.sum_erase_add s _ hv

/-- Uniform in the activity assignments, but allows a distinct radius
at each vertex of the fixed induced subgraph. -/
def VariableControlled (s : Finset V) (q : ℝ) (r : V → ℝ) : Prop :=
  ∀ z : V → ℂ, (∀ u ∈ s, ‖z u‖ = q) →
    G.partition s z ≠ 0 ∧ ∀ v ∈ s, ∃ hd : G.partition (s.erase v) z ≠ 0,
      ‖G.conditionalRatio s z v hd‖ ≤ r v

private theorem norm_twist (θ : V → ℝ) (t : Finset V) (z : V → ℂ) (u : V) :
    ‖twistOn θ t z u‖ = ‖z u‖ := by
  by_cases hu : u ∈ t
  · rw [twistOn, if_pos hu]
    exact norm_unit_mul _ _ (Complex.norm_exp_I_mul_ofReal _)
  · simp [twistOn, hu]

private theorem twist_insert (θ : V → ℝ) (z : V → ℂ) {a : V} {t : Finset V}
    (ha : a ∉ t) :
    twistOn θ (insert a t) z =
      Function.update (twistOn θ t z) a (phase (θ a) * twistOn θ t z a) := by
  funext u
  by_cases hu : u = a
  · subst u; simp [twistOn, ha]
  · simp [twistOn, hu]

/-- Same division-safe telescoping as R49, with vertex-specific radii. -/
theorem twist_product_at {s : Finset V} {q : ℝ} {r : V → ℝ}
    (ctrl : VariableControlled G s q r) (hr : ∀ u ∈ s, r u < 1)
    (θ : V → ℝ) (z : V → ℂ) (hz : ∀ u ∈ s, ‖z u‖ = q) (t : Finset V) (ht : t ⊆ s) :
    ∃ m : V → ℂ, (∀ u ∈ t, ‖m u‖ ≤ r u) ∧
      G.partition s (twistOn θ t z) =
        (∏ u ∈ t, (1 + phase (θ u)*m u)/(1+m u))*G.partition s z := by
  induction t using Finset.induction_on with
  | empty =>
    have hy : twistOn θ ∅ z = z := by funext u; simp [twistOn]
    exact ⟨fun _ => 0, by simp, by simp [hy]⟩
  | @insert a t ha ih =>
    obtain ⟨haS,htS⟩ := Finset.insert_subset_iff.mp ht
    obtain ⟨m,hm,he⟩ := ih htS
    let y := twistOn θ t z
    have hy (u) (hu : u ∈ s) : ‖y u‖ = q := (norm_twist θ t z u).trans (hz u hu)
    obtain ⟨hd,hR⟩ := (ctrl y hy).2 a haS
    let R := G.conditionalRatio s y a hd
    have h₁ : 1+R ≠ 0 := one_add_ne_zero_of_norm_lt_one (hR.trans_lt (hr a haS))
    let m' := Function.update m a R
    have hat : m' a = R := Function.update_self ..
    have hold (u) (hu : u ∈ t) : m' u = m u :=
      Function.update_of_ne (show u ≠ a from fun h => ha (h ▸ hu)) ..
    refine ⟨m',?_,?_⟩
    · intro u hu
      obtain rfl | hu := Finset.mem_insert.mp hu
      · rw [hat]; exact hR
      · rw [hold u hu]; exact hm u hu
    · have hp : (∏ u ∈ t, (1+phase (θ u)*m' u)/(1+m' u)) =
          ∏ u ∈ t, (1+phase (θ u)*m u)/(1+m u) := by
        exact Finset.prod_congr rfl fun u hu => by rw [hold u hu]
      calc
        _ = (1+phase (θ a)*R)/(1+R)*G.partition s y := by
          rw [twist_insert θ z ha]
          exact G.partition_modify_factor haS y _ hd h₁
        _ = _ := by
          change G.partition s y = _ at he
          rw [he,Finset.prod_insert ha,hp,hat,mul_assoc]

def radius (s : Finset V) (x α B : ℝ) (v : V) : ℝ :=
  Real.exp (-x-α*(B-load G s v))

private theorem radius_lt_one {s : Finset V} {x α B : ℝ}
    (hx : 0 < x) (hα : 0 ≤ α) (hb : G.WithinBudget s B) (v : V) (hv : v ∈ s) :
    radius G s x α B v < 1 := by
  apply Real.exp_lt_one_iff.mpr
  have h : load G s v ≤ B := hb v hv
  nlinarith only [hx,mul_nonneg hα (sub_nonneg.mpr h)]

private theorem degree_mono' {s t : Finset V} {d : ℕ} (h : DegreeLE G s d) (ht : t ⊆ s) :
    DegreeLE G t d := fun v hv =>
  (Finset.card_le_card (Finset.filter_subset_filter _ ht)).trans (h v (ht hv))

private theorem residual_message {s : Finset V} {v : V} (hv : v ∈ s)
    {L x α B : ℝ} {d : ℕ} (hx : 0 < x) (hα : 0 ≤ α) (hd : 0 < d)
    (hslope : 2*α*(Real.sinh x+α*Real.cosh x*(B/d))^2 ≤ Real.sinh x)
    (hcap : B ≤ 2*(L-x)*(Real.sinh x+α*Real.cosh x*(B/d)))
    (deg : DegreeLE G s d) (hb : G.WithinBudget s B)
    (small : VariableControlled G (s.erase v) (Real.exp (-L)) (radius G (s.erase v) x α B))
    (z : V → ℂ) (hz : ∀ u ∈ s, ‖z u‖ = Real.exp (-L)) :
    ∃ hden : G.partition (s.erase v) z ≠ 0,
      ‖G.conditionalRatio s z v hden‖ ≤ radius G s x α B v := by
  let t := s.erase v
  let θ (u : V) := G.edgeAngle s(v,u)
  let n := t.filter (G.graph.Adj v)
  have hn : n ⊆ t := Finset.filter_subset ..
  have ht : t ⊆ s := Finset.erase_subset v s
  have hcard : n.card ≤ d :=
    (Finset.card_le_card (Finset.filter_subset_filter _ ht)).trans (deg v hv)
  have hz' (u) (hu : u ∈ t) := hz u (ht hu)
  obtain ⟨m,hm,he⟩ := twist_product_at G small
    (radius_lt_one G hx hα (hb.erase G v)) θ z hz' n hn
  have hshift : G.partition t (G.shift v z) = G.partition t (twistOn θ n z) := by
    apply G.partition_congr
    intro u hu
    change phase (θ u)*z u = twistOn θ n z u
    by_cases h : G.graph.Adj v u
    · simp [twistOn, show u ∈ n from Finset.mem_filter.mpr ⟨hu,h⟩]
    · have hnot : u ∉ n := fun hu => h (Finset.mem_filter.mp hu).2
      simp [twistOn,hnot,θ,edgeAngle,SimpleGraph.mem_edgeSet,h,phase]
  have hden := (small z hz').1
  refine ⟨hden,?_⟩
  have hratio : G.conditionalRatio s z v hden =
      z v * ∏ u ∈ n, (1+phase (θ u)*m u)/(1+m u) := by
    change z v * G.partition t (G.shift v z) / G.partition t z = _
    rw [hshift,he,div_eq_iff hden,mul_assoc]
  have hrad (u) (hu : u ∈ n) : ‖m u‖ ≤ Real.exp (-(x+α*|θ u|)) := by
    apply (hm u hu).trans
    apply Real.exp_le_exp.mpr
    have h := load_erase_add G hv u
    have hB : load G s u ≤ B := hb u (ht (hn hu))
    change load G t u+|θ u|=load G s u at h
    change -x-α*(B-load G t u) ≤ -(x+α*|θ u|)
    nlinarith only [mul_nonneg hα (show 0 ≤ B-load G t u-|θ u| by linarith)]
  let b := load G s v
  have hb₀ : 0 ≤ b := load_nonneg G s v
  have hbs : b ≤ B := hb v hv
  have hsum : ∑ u ∈ n, |θ u| ≤ b :=
    Finset.sum_le_sum_of_subset_of_nonneg (hn.trans ht) (fun u _ _ => abs_nonneg (θ u))
  have hc := Real.sinh_pos_iff.mpr hx
  have hk : 0 ≤ α*Real.cosh x := mul_nonneg hα (Real.cosh_pos _).le
  have hj := sum_rational_le n (fun u => |θ u|) hc hk hb₀ hd hcard
    (fun u _ => abs_nonneg _) hsum
  have hcost := rational_budget hc hk hα hb₀ hbs hd hslope hcap
  have hsum' := hj.trans hcost
  rw [hratio,Complex.norm_mul,hz v hv,Complex.norm_prod]
  calc
    _ ≤ Real.exp (-L)*∏ u ∈ n, Real.exp (|θ u|/(2*(Real.sinh x+α*Real.cosh x*|θ u|))) :=
      mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun u hu => local_factor hx hα (θ u) (m u) (hrad u hu))) (Real.exp_pos _).le
    _ = Real.exp (-L+∑ u ∈ n, |θ u|/(2*(Real.sinh x+α*Real.cosh x*|θ u|))) := by
      rw [← Real.exp_sum,Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      change -L+∑ u ∈ n, |θ u|/(2*(Real.sinh x+α*Real.cosh x*|θ u|)) ≤ -x-α*(B-b)
      linarith only [hsum']

/-- R57 finite-degree obstruction for all finite simple graphs, including
cycles and signed angles. The bound is valid at its equality endpoints. -/
theorem residual_controlled (s : Finset V) {L x α B : ℝ} {d : ℕ}
    (hx : 0 < x) (hα : 0 ≤ α) (hd : 0 < d)
    (hslope : 2*α*(Real.sinh x+α*Real.cosh x*(B/d))^2 ≤ Real.sinh x)
    (hcap : B ≤ 2*(L-x)*(Real.sinh x+α*Real.cosh x*(B/d))) :
    DegreeLE G s d → G.WithinBudget s B →
      VariableControlled G s (Real.exp (-L)) (radius G s x α B) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro deg hb z hz
    have ratios (v) (hv : v ∈ s) := residual_message G hv hx hα hd hslope hcap deg hb
      (ih _ (Finset.erase_ssubset hv)
        (degree_mono' G deg (Finset.erase_subset v s)) (hb.erase G v)) z hz
    refine ⟨?_,ratios⟩
    rcases s.eq_empty_or_nonempty with h | ⟨v,hv⟩
    · simp [h]
    · obtain ⟨hd',hr⟩ := ratios v hv
      rw [G.partition_factor hv z hd']
      exact mul_ne_zero (one_add_ne_zero_of_norm_lt_one
        (hr.trans_lt (radius_lt_one G hx hα hb v hv))) hd'

theorem residual_nonvanishing {s : Finset V} {L x α B : ℝ} {d : ℕ}
    (hx : 0 < x) (hα : 0 ≤ α) (hd : 0 < d)
    (hslope : 2*α*(Real.sinh x+α*Real.cosh x*(B/d))^2 ≤ Real.sinh x)
    (hcap : B ≤ 2*(L-x)*(Real.sinh x+α*Real.cosh x*(B/d)))
    (deg : DegreeLE G s d) (hb : G.WithinBudget s B)
    (z : V → ℂ) (hz : ∀ u ∈ s, ‖z u‖ = Real.exp (-L)) :
    G.partition s z ≠ 0 :=
  (residual_controlled G s hx hα hd hslope hcap deg hb z hz).1

#print axioms sum_rational_le
#print axioms rational_budget
#print axioms twist_product_at
#print axioms residual_controlled
#print axioms residual_nonvanishing

end
end RelationalCompatibility.ResidualDegree
