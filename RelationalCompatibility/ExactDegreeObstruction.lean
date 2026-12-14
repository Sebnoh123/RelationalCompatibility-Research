import RelationalCompatibility.ResidualDegree
import RelationalCompatibility.ExactDegreeWitness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Exact finite-degree criterion, including exceptional degree caps,
using a strict graph-deletion invariant and a scalar tangent envelope. -/
namespace RelationalCompatibility.ExactDegree
open Classical PhaseGraph DegreeObstruction ResidualDegree
noncomputable section

/-- Strict disk gain, including zero effective angle. -/
theorem strict_gain {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (θ : ℝ) (m : ℂ) (hm : ‖m‖ < Real.exp (-X))
    (hscalar : |Real.sin (θ/2)| ≤ Real.sinh X * Real.sinh Y) :
    ‖(1+phase θ*m)/(1+m)‖ < Real.exp Y := by
  by_cases hzero : |Real.sin (θ/2)| = 0
  · have h := mobius_phase_le hX hm.le θ
    rw [hzero, zero_div, Real.arsinh_zero, Real.exp_zero] at h
    exact h.trans_lt (Real.one_lt_exp_iff.mpr hY)
  · let r := (‖m‖ + Real.exp (-X))/2
    have hr : 0 < r := by dsimp [r]; positivity
    have hmr : ‖m‖ ≤ r := by dsimp [r]; linarith
    have hrX : r < Real.exp (-X) := by dsimp [r]; linarith
    let W := -Real.log r
    have hWX : X < W := by
      have h := Real.log_lt_log hr hrX
      rw [Real.log_exp] at h
      dsimp [W]; linarith
    have hW : 0 < W := hX.trans hWX
    have hmW : ‖m‖ ≤ Real.exp (-W) := by
      simpa [W, Real.exp_log hr] using hmr
    have hsX := Real.sinh_pos_iff.mpr hX
    have hsW := Real.sinh_pos_iff.mpr hW
    have hs := lt_of_le_of_ne (abs_nonneg (Real.sin (θ/2))) (Ne.symm hzero)
    have hcmp : |Real.sin (θ/2)| / Real.sinh W < Real.sinh Y := by
      apply (div_lt_iff₀ hsW).mpr
      exact hscalar.trans_lt (by
        calc
          Real.sinh X * Real.sinh Y < Real.sinh W * Real.sinh Y :=
            mul_lt_mul_of_pos_right (Real.sinh_lt_sinh.mpr hWX)
              (Real.sinh_pos_iff.mpr hY)
          _ = _ := mul_comm _ _)
    have h := Real.arsinh_strictMono hcmp
    rw [Real.arsinh_sinh] at h
    exact (mobius_phase_le hW hmW θ).trans_lt (Real.exp_lt_exp.mpr h)

/-- A strict factor bound survives padding a nonzero number of slots,
including when the actual neighbor set is empty. -/
theorem strict_padded_product {ι : Type*} (s : Finset ι) (f y : ι → ℝ)
    {c b load : ℝ} {k : ℕ} (hc : 0<c) (hb : 0≤b) (hk : 0<k)
    (hcard : s.card≤k) (hload : ∑ i ∈ s, y i≤load)
    (hf : ∀ i ∈ s, 0≤f i) (hstrict : ∀ i ∈ s, f i<Real.exp (c+b*y i)) :
    ∏ i ∈ s, f i < Real.exp ((k:ℝ)*c+b*load) := by
  have hsum : ∑ i ∈ s, (c+b*y i) ≤ (k:ℝ)*c+b*load := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc.le)
      (mul_le_mul_of_nonneg_left hload hb)
  rcases s.eq_empty_or_nonempty with he | hn
  · subst s
    simp only [Finset.prod_empty, Real.one_lt_exp_iff]
    simp only [Finset.sum_empty] at hload
    have hk' : 0<(k:ℝ) := by exact_mod_cast hk
    exact add_pos_of_pos_of_nonneg (mul_pos hk' hc) (mul_nonneg hb hload)
  · let g (i : ι) := (f i+Real.exp (c+b*y i))/2
    have hg (i) (hi : i∈s) : 0<g i := by
      dsimp [g]
      exact div_pos (add_pos_of_nonneg_of_pos (hf i hi) (Real.exp_pos _)) (by norm_num)
    have hg' (i) (hi : i∈s) : g i<Real.exp (c+b*y i) := by
      dsimp [g]; linarith [hstrict i hi]
    calc
      _ ≤ ∏ i ∈ s, g i := Finset.prod_le_prod hf (fun i hi => by dsimp [g]; linarith [hstrict i hi])
      _ < ∏ i ∈ s, Real.exp (c+b*y i) := Finset.prod_lt_prod_of_nonempty hg hg' hn
      _ = Real.exp (∑ i ∈ s, (c+b*y i)) := by rw [Real.exp_sum]
      _ ≤ _ := Real.exp_le_exp.mpr hsum

/-- A common tangent implies the global scalar envelope. We work with
the derivative of the difference, which is monotone on the principal
angle interval; monotonicity of the hyperbolic factors handles larger
absolute angles without any phase wrapping. -/
theorem tangent_envelope {a c b t : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hb : 0 ≤ b) (ht : t ∈ Set.Icc 0 Real.pi)
    (hval : Real.sinh (a+b*t)*Real.sinh (c+b*t) = Real.sin (t/2))
    (hslope : b*Real.sinh (a+c+2*b*t) = Real.cos (t/2)/2) :
    ∀ θ : ℝ, |Real.sin (θ/2)| ≤
      Real.sinh (a+b*|θ|)*Real.sinh (c+b*|θ|) := by
  let f (u : ℝ) := Real.sinh (a+b*u)*Real.sinh (c+b*u)-Real.sin (u/2)
  let f' (u : ℝ) := b*Real.sinh (a+c+2*b*u)-Real.cos (u/2)/2
  have hf (u : ℝ) : HasDerivAt f (f' u) u := by
    have ha' : HasDerivAt (fun v : ℝ => a+b*v) b u := by
      simpa using (((hasDerivAt_id u).const_mul b).const_add a)
    have hc' : HasDerivAt (fun v : ℝ => c+b*v) b u := by
      simpa using (((hasDerivAt_id u).const_mul b).const_add c)
    have hh : HasDerivAt (fun v : ℝ => v/2) (1/2) u := by
      simpa using (hasDerivAt_id u).div_const (2:ℝ)
    have h := (((Real.hasDerivAt_sinh (a+b*u)).comp u ha').mul
      ((Real.hasDerivAt_sinh (c+b*u)).comp u hc')).sub
      ((Real.hasDerivAt_sin (u/2)).comp u hh)
    change HasDerivAt f _ u at h
    convert h using 1
    dsimp [f']
    rw [show a+c+2*b*u = (a+b*u)+(c+b*u) by ring, Real.sinh_add]
    ring
  have hcont : Continuous f := continuous_iff_continuousAt.mpr
    (fun u => (hf u).continuousAt)
  have hmono : MonotoneOn f' (Set.Icc 0 Real.pi) := by
    intro u hu v hv huv
    have hsh : Real.sinh (a+c+2*b*u) ≤ Real.sinh (a+c+2*b*v) :=
      Real.sinh_le_sinh.mpr (by nlinarith only [mul_nonneg hb (sub_nonneg.mpr huv)])
    have hcos : Real.cos (v/2) ≤ Real.cos (u/2) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hu.1])
        (by linarith [hv.2, Real.pi_pos]) (by linarith)
    dsimp [f']
    linarith only [mul_le_mul_of_nonneg_left hsh hb,hcos]
  have hft : f t = 0 := by dsimp [f]; linarith only [hval]
  have hdt : f' t = 0 := by dsimp [f']; linarith only [hslope]
  have hprincipal (u : ℝ) (hu : u ∈ Set.Icc 0 Real.pi) : 0 ≤ f u := by
    rcases lt_trichotomy u t with hlt | rfl | hgt
    · obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope f f' hlt
        hcont.continuousOn (fun v _ => hf v)
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at he
      have hv' : v ∈ Set.Icc 0 Real.pi :=
        ⟨hu.1.trans hv.1.le, hv.2.le.trans ht.2⟩
      have hle : f' v ≤ 0 := (hmono hv' ht hv.2.le).trans (le_of_eq hdt)
      nlinarith only [he,hft,mul_nonpos_of_nonpos_of_nonneg hle (sub_nonneg.mpr hlt.le)]
    · rw [hft]
    · obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope f f' hgt
        hcont.continuousOn (fun v _ => hf v)
      rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at he
      have hv' : v ∈ Set.Icc 0 Real.pi :=
        ⟨ht.1.trans hv.1.le,hv.2.le.trans hu.2⟩
      have hge : 0 ≤ f' v := (le_of_eq hdt.symm).trans (hmono ht hv' hv.1.le)
      nlinarith only [he,hft,mul_nonneg hge (sub_nonneg.mpr hgt.le)]
  intro θ
  let u := |θ|
  have hu : 0 ≤ u := abs_nonneg θ
  have habs : |Real.sin (θ/2)| = |Real.sin (u/2)| := by
    by_cases h : 0 ≤ θ
    · simp [u,abs_of_nonneg h]
    · rw [show u = -θ from abs_of_neg (lt_of_not_ge h),
        show -θ/2 = -(θ/2) by ring,Real.sin_neg,abs_neg]
  change |Real.sin (θ/2)| ≤ Real.sinh (a+b*u)*Real.sinh (c+b*u)
  rw [habs]
  by_cases h : u ≤ Real.pi
  · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [Real.pi_pos]))]
    have hh := hprincipal u ⟨hu,h⟩
    dsimp [f] at hh
    linarith
  · have hpi := hprincipal Real.pi ⟨Real.pi_pos.le,le_rfl⟩
    dsimp [f] at hpi
    rw [Real.sin_pi_div_two] at hpi
    have hab : a+b*Real.pi ≤ a+b*u := by
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) hb]
    have hcb : c+b*Real.pi ≤ c+b*u := by
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) hb]
    have hmul : Real.sinh (a+b*Real.pi)*Real.sinh (c+b*Real.pi) ≤
        Real.sinh (a+b*u)*Real.sinh (c+b*u) :=
      mul_le_mul (Real.sinh_le_sinh.mpr hab) (Real.sinh_le_sinh.mpr hcb)
        (Real.sinh_nonneg_iff.mpr (by positivity))
        (Real.sinh_nonneg_iff.mpr (by positivity))
    exact (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩).trans
      ((sub_nonneg.mp hpi).trans hmul)

variable {V : Type*} [DecidableEq V] (G : PhaseGraph V)

def StrictControlled (s : Finset V) (q : ℝ) (r : V → ℝ) : Prop :=
  ∀ z : V → ℂ, (∀ u ∈ s, ‖z u‖ = q) →
    G.partition s z ≠ 0 ∧ ∀ v ∈ s, ∃ hd : G.partition (s.erase v) z ≠ 0,
      ‖G.conditionalRatio s z v hd‖ < r v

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
theorem strict_twist_product_at {s : Finset V} {q : ℝ} {r : V → ℝ}
    (ctrl : StrictControlled G s q r) (hr : ∀ u ∈ s, r u ≤ 1)
    (θ : V → ℝ) (z : V → ℂ) (hz : ∀ u ∈ s, ‖z u‖ = q) (t : Finset V) (ht : t ⊆ s) :
    ∃ m : V → ℂ, (∀ u ∈ t, ‖m u‖ < r u) ∧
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
    have h₁ : 1+R ≠ 0 := one_add_ne_zero_of_norm_lt_one (hR.trans_le (hr a haS))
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


def slots (s : Finset V) (d : ℕ) (v : V) : ℕ :=
  max d (s.filter (G.graph.Adj v)).card

def affineRadius (s : Finset V) (L c b : ℝ) (d : ℕ) (v : V) : ℝ :=
  Real.exp (-L+(slots G s d v:ℝ)*c+b*load G s v)

private theorem degree_mono' {s t : Finset V} {d : ℕ} (h : DegreeLE G s d) (ht : t ⊆ s) :
    DegreeLE G t d := fun v hv =>
  (Finset.card_le_card (Finset.filter_subset_filter _ ht)).trans (h v (ht hv))

private theorem affine_radius_le_one {s : Finset V} {L c b B : ℝ} {d : ℕ}
    (hc : 0<c) (hb : 0≤b) (hroot : ((d:ℝ)+1)*c+b*B≤L)
    (deg : DegreeLE G s (d+1)) (budget : G.WithinBudget s B)
    (v : V) (hv : v∈s) : affineRadius G s L c b d v≤1 := by
  apply Real.exp_le_one_iff.mpr
  have hs : slots G s d v≤d+1 := max_le (Nat.le_succ _) (deg v hv)
  have hs' : (slots G s d v:ℝ)≤(d:ℝ)+1 := by exact_mod_cast hs
  have hl : load G s v≤B := budget v hv
  linarith only [hroot,mul_le_mul_of_nonneg_right hs' hc.le,mul_le_mul_of_nonneg_left hl hb]

private theorem slots_after_erase {s : Finset V} {v u : V} {d : ℕ}
    (hv : v∈s) (hu : u∈s.erase v) (ha : G.graph.Adj v u)
    (deg : DegreeLE G s (d+1)) :
    slots G (s.erase v) d u=d := by
  have hv' : v∈s.filter (G.graph.Adj u) := Finset.mem_filter.mpr ⟨hv,ha.symm⟩
  have he : (s.erase v).filter (G.graph.Adj u)=(s.filter (G.graph.Adj u)).erase v := by
    ext w
    simp only [Finset.mem_filter,Finset.mem_erase]
    tauto
  have hdeg := deg u (Finset.mem_of_mem_erase hu)
  unfold slots
  rw [he, Finset.card_erase_of_mem hv']
  exact max_eq_left (by omega)

private theorem affine_message {s : Finset V} {v : V} (hv : v ∈ s)
    {L a c b B : ℝ} {d : ℕ} (hd : 0 < d) (ha : 0 < a) (hc : 0 < c)
    (hb : 0 ≤ b) (hreserve : a+(d:ℝ)*c+b*B ≤ L)
    (hroot : ((d:ℝ)+1)*c+b*B ≤ L)
    (hscalar : ∀ θ : ℝ, |Real.sin (θ/2)| ≤
      Real.sinh (a+b*|θ|)*Real.sinh (c+b*|θ|))
    (deg : DegreeLE G s (d+1)) (budget : G.WithinBudget s B)
    (small : StrictControlled G (s.erase v) (Real.exp (-L))
      (affineRadius G (s.erase v) L c b d))
    (z : V → ℂ) (hz : ∀ u ∈ s, ‖z u‖ = Real.exp (-L)) :
    ∃ hden : G.partition (s.erase v) z ≠ 0,
      ‖G.conditionalRatio s z v hden‖ < affineRadius G s L c b d v := by
  let t := s.erase v
  let θ (u : V) := G.edgeAngle s(v,u)
  let n := t.filter (G.graph.Adj v)
  have hn : n ⊆ t := Finset.filter_subset ..
  have ht : t ⊆ s := Finset.erase_subset v s
  have hcard : n.card ≤ slots G s d v :=
    (Finset.card_le_card (Finset.filter_subset_filter _ ht)).trans (le_max_right _ _)
  have hz' (u) (hu : u ∈ t) := hz u (ht hu)
  obtain ⟨m,hm,he⟩ := strict_twist_product_at G small
    (affine_radius_le_one G hc hb hroot (degree_mono' G deg ht) (budget.erase G v)) θ z hz' n hn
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

  have hrad (u) (hu : u∈n) : ‖m u‖ < Real.exp (-(a+b*|θ u|)) := by
    apply (hm u hu).trans_le
    apply Real.exp_le_exp.mpr
    have hu' := Finset.mem_filter.mp hu
    have hslots := slots_after_erase G hv hu'.1 hu'.2 deg
    have hload := load_erase_add G hv u
    have hB : load G s u≤B := budget u (ht hu'.1)
    change load G t u+|θ u|=load G s u at hload
    change -L+(slots G t d u:ℝ)*c+b*load G t u≤-(a+b*|θ u|)
    rw [hslots]
    linarith only [hreserve, mul_le_mul_of_nonneg_left (show load G t u+|θ u|≤B by linarith) hb]
  have hsum : ∑ u ∈ n, |θ u|≤load G s v :=
    Finset.sum_le_sum_of_subset_of_nonneg (hn.trans ht) (fun u _ _ => abs_nonneg (θ u))
  have hfac (u) (hu : u∈n) :
      ‖(1+phase (θ u)*m u)/(1+m u)‖ < Real.exp (c+b*|θ u|) :=
    strict_gain (by positivity) (by positivity) (θ u) (m u) (hrad u hu) (hscalar (θ u))
  have hp := strict_padded_product n
    (fun u => ‖(1+phase (θ u)*m u)/(1+m u)‖) (fun u => |θ u|)
    hc hb (hd.trans_le (le_max_left _ _)) hcard hsum (fun _ _ => norm_nonneg _) hfac
  rw [hratio,Complex.norm_mul,hz v hv,Complex.norm_prod]
  calc
    _ < Real.exp (-L)*Real.exp ((slots G s d v:ℝ)*c+b*load G s v) :=
      mul_lt_mul_of_pos_left hp (Real.exp_pos _)
    _ = _ := by rw [← Real.exp_add]; unfold affineRadius; congr 1; ring

/-- Conditional all-graph nonvanishing, including equality in the root
budget inequality. Establishing the exact scalar envelope is separate. -/
theorem affine_controlled (s : Finset V) {L a c b B : ℝ} {d : ℕ}
    (hd : 0<d) (ha : 0<a) (hc : 0<c) (hb : 0≤b)
    (hreserve : a+(d:ℝ)*c+b*B≤L)
    (hroot : ((d:ℝ)+1)*c+b*B≤L)
    (hscalar : ∀ θ : ℝ, |Real.sin (θ/2)| ≤
      Real.sinh (a+b*|θ|)*Real.sinh (c+b*|θ|)) :
    DegreeLE G s (d+1) → G.WithinBudget s B →
      StrictControlled G s (Real.exp (-L)) (affineRadius G s L c b d) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro deg budget z hz
    have ratios (v) (hv : v∈s) := affine_message G hv hd ha hc hb hreserve hroot hscalar
      deg budget (ih _ (Finset.erase_ssubset hv)
        (degree_mono' G deg (Finset.erase_subset v s)) (budget.erase G v)) z hz
    refine ⟨?_,ratios⟩
    rcases s.eq_empty_or_nonempty with he | ⟨v,hv⟩
    · simp [he]
    · obtain ⟨hden,hr⟩ := ratios v hv
      rw [G.partition_factor hv z hden]
      exact mul_ne_zero (one_add_ne_zero_of_norm_lt_one
        (hr.trans_le (affine_radius_le_one G hc hb hroot deg budget v hv))) hden

/-- Exact finite-degree variational maximum. -/
def degreeMaximum (L : ℝ) (d : ℕ) : ℝ :=
  sSup ((fun x : ℝ => Real.sinh x * Real.sinh ((L-x)/(d:ℝ))) '' Set.Icc 0 L)

/-- Attainment and the stationary condition, in cross-multiplied form.
In particular the maximizing reserved-edge coordinate is at least the
per-child coordinate, which is essential to the root budget inequality. -/
theorem degreeMaximum_attained {L : ℝ} {d : ℕ} (hL : 0<L) (hd : 0<d) :
    ∃ x ∈ Set.Ioo 0 L,
      let y := (L-x)/(d:ℝ)
      0<y ∧ y≤x ∧
      Real.sinh x*Real.cosh y=(d:ℝ)*Real.cosh x*Real.sinh y ∧
      degreeMaximum L d=Real.sinh x*Real.sinh y ∧
      ∀ u ∈ Set.Icc 0 L,
        Real.sinh u*Real.sinh ((L-u)/(d:ℝ))≤degreeMaximum L d := by
  let f (u : ℝ) := Real.sinh u*Real.sinh ((L-u)/(d:ℝ))
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hf : Continuous f := Real.continuous_sinh.mul
    (Real.continuous_sinh.comp ((continuous_const.sub continuous_id).div_const (d:ℝ)))
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hL.le) hf.continuousOn
  have hmid : 0<f (L/2) := by
    dsimp [f]
    exact mul_pos (Real.sinh_pos_iff.mpr (by linarith))
      (Real.sinh_pos_iff.mpr (div_pos (by linarith) hd'))
  have hfx := hmid.trans_le (isMaxOn_iff.mp hmax (L/2) ⟨by linarith,by linarith⟩)
  have hx0 : 0<x := lt_of_le_of_ne hx.1 (by rintro rfl; simp [f] at hfx)
  have hxL : x<L := lt_of_le_of_ne hx.2 (by rintro rfl; simp [f] at hfx)
  let y := (L-x)/(d:ℝ)
  have hy : 0<y := div_pos (sub_pos.mpr hxL) hd'
  have hdy : HasDerivAt (fun u : ℝ => (L-u)/(d:ℝ)) (-1/(d:ℝ)) x := by
    simpa using (((hasDerivAt_id x).const_sub L).div_const (d:ℝ))
  have hder : HasDerivAt f
      (Real.cosh x*Real.sinh y+Real.sinh x*(Real.cosh y*(-1/(d:ℝ)))) x := by
    simpa [f,y] using (Real.hasDerivAt_sinh x).mul
      ((Real.hasDerivAt_sinh y).comp x hdy)
  have hzero := (hmax.isLocalMax (Icc_mem_nhds hx0 hxL)).hasDerivAt_eq_zero hder
  have hdiv : Real.cosh x*Real.sinh y =
      (Real.sinh x*Real.cosh y)/(d:ℝ) := by
    calc
      _ = -(Real.sinh x*(Real.cosh y*(-1/(d:ℝ)))) := by linarith only [hzero]
      _ = _ := by ring
  have he : Real.sinh x*Real.cosh y=(d:ℝ)*Real.cosh x*Real.sinh y := by
    have h := (eq_div_iff hd'.ne').mp hdiv
    calc
      _ = (Real.cosh x*Real.sinh y)*(d:ℝ) := h.symm
      _ = _ := by ring
  have hyx : y≤x := by
    apply sub_nonneg.mp
    apply Real.sinh_nonneg_iff.mp
    rw [Real.sinh_sub,he]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd1)
      (mul_nonneg (Real.cosh_pos x).le (Real.sinh_pos_iff.mpr hy).le)]
  have hgreat : IsGreatest (f '' Set.Icc 0 L) (f x) :=
    ⟨⟨x,hx,rfl⟩,fun _ ⟨u,hu,he'⟩ => he' ▸ isMaxOn_iff.mp hmax u hu⟩
  have hM : degreeMaximum L d=f x := hgreat.csSup_eq
  refine ⟨x,⟨hx0,hxL⟩,hy,hyx,he,hM,?_⟩
  intro u hu
  rw [hM]
  exact isMaxOn_iff.mp hmax u hu

private theorem sinh_le_mul_cosh {x : ℝ} (hx : 0<x) :
    Real.sinh x≤x*Real.cosh x := by
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hx
    Real.continuous_sinh.continuousOn (fun u _ => Real.hasDerivAt_sinh u)
  simp only [Real.sinh_zero,sub_zero,eq_div_iff hx.ne'] at he
  have hle := Real.cosh_le_cosh.mpr (show |v|≤|x| by
    simpa [abs_of_pos hv.1,abs_of_pos hx] using hv.2.le)
  nlinarith only [he,mul_nonneg hx.le (sub_nonneg.mpr hle)]

private theorem product_lt_coordinate {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    Real.sinh x*Real.sinh y < x*Real.sinh (x+y) := by
  have hsx := Real.sinh_pos_iff.mpr hx
  have hsy := Real.sinh_pos_iff.mpr hy
  calc
    _ ≤ (x*Real.cosh x)*Real.sinh y :=
      mul_le_mul_of_nonneg_right (sinh_le_mul_cosh hx) hsy.le
    _ < x*Real.sinh (x+y) := by
      rw [Real.sinh_add]
      nlinarith only [mul_pos hx (mul_pos hsx (Real.cosh_pos y))]

private theorem sin_tangent_at_zero {v : ℝ} (hv : v∈Set.Icc 0 (Real.pi/2)) :
    v*Real.cos v≤Real.sin v := by
  rcases hv.1.eq_or_lt with h | hp
  · simp [←h]
  · obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hp
      Real.continuous_sin.continuousOn (fun u _ => Real.hasDerivAt_sin u)
    simp only [Real.sin_zero,sub_zero,eq_div_iff hp.ne'] at he
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hu.1.le
      (show v≤Real.pi by linarith [hv.2,Real.pi_pos]) hu.2.le
    nlinarith only [he,mul_nonneg hp.le (sub_nonneg.mpr hcos)]

/-- Construct a common tangent and both graph-budget inequalities from
a maximizing pair. The proof does not assume equal edge strengths. -/
theorem tangent_parameters {L x y t B : ℝ} {d : ℕ}
    (hx : 0<x) (hy : 0<y) (hyx : y≤x)
    (hL : x+(d:ℝ)*y=L) (ht : t∈Set.Icc 0 Real.pi)
    (hval : Real.sinh x*Real.sinh y=Real.sin (t/2))
    (hB : B≤((d:ℝ)+1)*t) :
    ∃ a c b : ℝ, 0<a ∧ 0<c ∧ 0≤b ∧
      a+(d:ℝ)*c+b*B≤L ∧ ((d:ℝ)+1)*c+b*B≤L ∧
      ∀ θ : ℝ, |Real.sin (θ/2)|≤
        Real.sinh (a+b*|θ|)*Real.sinh (c+b*|θ|) := by
  let b := Real.cos (t/2)/(2*Real.sinh (x+y))
  let a := x-b*t
  let c := y-b*t
  have hsxy := Real.sinh_pos_iff.mpr (add_pos hx hy)
  have ht' : t/2∈Set.Icc 0 (Real.pi/2) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hb : 0≤b := div_nonneg
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht'.1,Real.pi_pos],ht'.2⟩)
    (by positivity)
  have hbt : b*t*Real.sinh (x+y)≤Real.sinh x*Real.sinh y := calc
    _ = (t/2)*Real.cos (t/2) := by dsimp [b]; field_simp [hsxy.ne'] <;> ring
    _ ≤ Real.sin (t/2) := sin_tangent_at_zero ht'
    _ = _ := hval.symm
  have hbx : b*t<x := by
    by_contra! hn
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hn hsxy.le))
      (hbt.trans_lt (product_lt_coordinate hx hy))
  have hby : b*t<y := by
    have hh : Real.sinh x*Real.sinh y<y*Real.sinh (x+y) := by
      simpa only [mul_comm (Real.sinh y),add_comm y x] using product_lt_coordinate hy hx
    by_contra! hn
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hn hsxy.le)) (hbt.trans_lt hh)
  have ha : 0<a := sub_pos.mpr hbx
  have hc : 0<c := sub_pos.mpr hby
  have hbudget := mul_le_mul_of_nonneg_left hB hb
  have hreserve : a+(d:ℝ)*c+b*B≤L := by
    dsimp [a,c]
    nlinarith only [hL,hbudget]
  have hroot : ((d:ℝ)+1)*c+b*B≤L := by
    dsimp [c]
    nlinarith only [hL,hbudget,hyx]
  have he1 : a+b*t=x := by dsimp [a]; ring
  have he2 : c+b*t=y := by dsimp [c]; ring
  have hsum : a+c+2*b*t=x+y := by dsimp [a,c]; ring
  have hslope : b*Real.sinh (a+c+2*b*t)=Real.cos (t/2)/2 := by
    rw [hsum]
    dsimp [b]
    field_simp [hsxy.ne'] <;> ring
  exact ⟨a,c,b,ha,hc,hb,hreserve,hroot,
    tangent_envelope ha hc hb ht (by rw [he1,he2,hval]) hslope⟩

/-- When the variational maximum is at least one, a constant scalar
envelope suffices, so no finite budget can permit cancellation. Otherwise
use the principal inverse sine and the tangent parameters. -/
theorem exact_degree_nonvanishing {L B : ℝ} {d : ℕ}
    (hL : 0<L) (hd : 0<d)
    (hsmall : Real.sin (min (B/((d:ℝ)+1)) Real.pi/2)≤degreeMaximum L d)
    {s : Finset V} (deg : DegreeLE G s (d+1)) (budget : G.WithinBudget s B)
    (z : V → ℂ) (hz : ∀ u ∈ s, ‖z u‖=Real.exp (-L)) :
    G.partition s z≠0 := by
  obtain ⟨x,hx,hy,hyx,_,hm,_⟩ := degreeMaximum_attained hL hd
  let y := (L-x)/(d:ℝ)
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hxy : x+(d:ℝ)*y=L := by dsimp [y]; field_simp [hd'.ne'] <;> ring
  by_cases hlarge : 1≤degreeMaximum L d
  · have hscalar (θ : ℝ) : |Real.sin (θ/2)|≤
        Real.sinh (x+0*|θ|)*Real.sinh (y+0*|θ|) := by
      simp only [zero_mul,add_zero]
      exact (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩).trans
        (hlarge.trans_eq hm)
    exact (affine_controlled G s hd hx.1 hy (le_refl (0:ℝ))
      (by simpa using hxy.le) (by simp only [zero_mul,add_zero]; nlinarith only [hxy,hyx])
      hscalar deg budget z hz).1
  · let M := degreeMaximum L d
    have hM0 : 0<M := by
      rw [show M=Real.sinh x*Real.sinh y from hm]
      exact mul_pos (Real.sinh_pos_iff.mpr hx.1) (Real.sinh_pos_iff.mpr hy)
    have hM1 : M<1 := lt_of_not_ge hlarge
    let t := 2*Real.arcsin M
    have ht0 : 0<t := by dsimp [t]; linarith [Real.arcsin_pos.mpr hM0]
    have htπ : t<Real.pi := by dsimp [t]; linarith [Real.arcsin_lt_pi_div_two.mpr hM1]
    have hsin : Real.sin (t/2)=M := by
      rw [show t/2=Real.arcsin M by dsimp [t]; ring]
      exact Real.sin_arcsin (by linarith) hM1.le
    have hD : 0<(d:ℝ)+1 := by positivity
    have hBt : B/((d:ℝ)+1)≤t := by
      by_contra! hn
      have hlt : t<min (B/((d:ℝ)+1)) Real.pi := lt_min hn htπ
      have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (show -(Real.pi/2)≤t/2 by linarith [Real.pi_pos])
        (show min (B/((d:ℝ)+1)) Real.pi/2≤Real.pi/2 by
          linarith [min_le_right (B/((d:ℝ)+1)) Real.pi])
        (show t/2<min (B/((d:ℝ)+1)) Real.pi/2 by linarith)
      rw [hsin] at hs
      exact (not_lt_of_ge hsmall) hs
    have hB : B≤((d:ℝ)+1)*t := by
      have h := (div_le_iff₀ hD).mp hBt
      simpa only [mul_comm t] using h
    obtain ⟨a,c,b,ha,hc,hb,hreserve,hroot,henv⟩ :=
      tangent_parameters hx.1 hy hyx hxy ⟨ht0.le,htπ.le⟩
        (hm.symm.trans hsin.symm) hB
    exact (affine_controlled G s hd ha hc hb hreserve hroot henv deg budget z hz).1

/-- Exact finite-degree criterion for all caps D=d+1≥2,
nonnegative relative incident budget and positive log-activity bias.
This is over arbitrary finite graphs, not fixed graph order. -/
theorem exact_cap_iff {L B : ℝ} {d : ℕ}
    (hL : 0<L) (hd : 0<d) (hB : 0≤B) :
    d+1∈SharpDegree.successfulCaps L B ↔
      degreeMaximum L d<Real.sin (min (B/((d:ℝ)+1)) Real.pi/2) := by
  constructor
  · rintro ⟨_,W,s,H,z,deg,hz,budget,hzero⟩
    by_contra! hn
    exact (exact_degree_nonvanishing H hL hd hn deg budget z hz) hzero
  · intro hgap
    let t := min (B/((d:ℝ)+1)) Real.pi
    have hD : 0<(d:ℝ)+1 := by positivity
    have ht : t∈Set.Icc 0 Real.pi :=
      ⟨le_min (div_nonneg hB hD.le) Real.pi_pos.le,min_le_right _ _⟩
    obtain ⟨x,_,_,_,_,_,hM⟩ := degreeMaximum_attained hL hd
    obtain ⟨n,T,_,_,_,hdeg,hz,hbud,hzero⟩ :=
      TreeWitness.exact_gap_tree hL hd ht hgap hM
    have hbudget : ((d:ℝ)+1)*t≤B := by
      have hh : t≤B/((d:ℝ)+1) := min_le_left _ _
      have hh' := (le_div_iff₀ hD).mp hh
      simpa only [mul_comm t] using hh'
    exact ⟨by omega,T.V,Finset.univ,T.net,T.activity,hdeg,(fun u _ => hz u),
      fun v hv => (hbud v hv).trans hbudget,hzero⟩

/-- An isolated vertex factors out of the partition function. -/
theorem isolated_factor {s : Finset V} {v : V} (hv : v∈s)
    (hiso : ∀ u ∈ s.erase v, ¬G.graph.Adj v u) (z : V → ℂ) :
    G.partition s z = (1+z v)*G.partition (s.erase v) z := by
  have he : G.partition (s.erase v) (G.shift v z)=G.partition (s.erase v) z := by
    apply G.partition_congr
    intro u hu
    simp [shift,edgeAngle,SimpleGraph.mem_edgeSet,hiso u hu,phase]
  rw [G.partition_delete hv,he]
  ring

/-- At degree zero the budget is irrelevant. -/
theorem degree_zero_nonvanishing {L : ℝ} (hL : 0<L)
    {s : Finset V} (deg : DegreeLE G s 0) (z : V → ℂ)
    (hz : ∀ u ∈ s, ‖z u‖=Real.exp (-L)) : G.partition s z≠0 := by
  obtain ⟨x,hx,_,_,_⟩ := criticalBudget_attained hL
  have hb : G.WithinBudget s 0 := (G.withinBudget_iff_neighbors s 0).mpr (by
    intro v hv
    have hem := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (deg v hv))
    simp [hem])
  have hC : 0≤2*(L-x)*Real.sinh x := by
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.2.le))
      (Real.sinh_nonneg_iff.mpr hx.1.le)
  exact (G.controlled_of_budget s hx.1 (fun v hv => (hb v hv).trans hC) z hz).1

private theorem sine_budget {B θ : ℝ} (h : |θ|≤B) :
    |Real.sin (θ/2)|≤Real.sin (min B Real.pi/2) := by
  have hB : 0≤B := (abs_nonneg θ).trans h
  by_cases hπ : Real.pi≤B
  · rw [min_eq_right hπ,Real.sin_pi_div_two]
    exact abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  · have hBπ : B≤Real.pi := le_of_not_ge hπ
    rw [min_eq_left hBπ]
    have he : |Real.sin (θ/2)|=Real.sin (|θ|/2) := by
      have hs : 0≤Real.sin (|θ|/2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by linarith [h.trans hBπ,Real.pi_pos])
      by_cases ht : 0≤θ
      · simpa [abs_of_nonneg ht] using abs_of_nonneg hs
      · rw [abs_of_neg (lt_of_not_ge ht),
          show -θ/2=-(θ/2) by ring,Real.sin_neg]
        have hsin : 0≤ -Real.sin (θ/2) := by
          simpa [abs_of_neg (lt_of_not_ge ht),show -θ/2=-(θ/2) by ring,Real.sin_neg] using hs
        exact abs_of_nonpos (by linarith)
    rw [he]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg θ,Real.pi_pos])
      (by linarith) (by linarith)

/-- Degree one is a matching plus isolated vertices. Below the single-edge
threshold every component is noncancelling, hence so is the graph. -/
theorem degree_one_nonvanishing {L B : ℝ} (hL : 0<L)
    (hsmall : Real.sin (min B Real.pi/2)<Real.sinh L*Real.sinh L)
    {s : Finset V} (deg : DegreeLE G s 1) (budget : G.WithinBudget s B)
    (z : V → ℂ) (hz : ∀ u ∈ s, ‖z u‖=Real.exp (-L)) : G.partition s z≠0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|⟨v,hv⟩
    · simp [he]
    let t := s.erase v
    have ht : t⊆s := Finset.erase_subset v s
    have ht' : t⊂s := Finset.erase_ssubset hv
    have hz' (u) (hu : u∈t) := hz u (ht hu)
    have hden := ih t ht' (degree_mono' G deg ht) (budget.erase G v) hz'
    let n := t.filter (G.graph.Adj v)
    have hn : n.card≤1 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ ht)).trans (deg v hv)
    have hq : Real.exp (-L)<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hL)
    rcases n.eq_empty_or_nonempty with hem|hne
    · have hiso (u) (hu : u∈t) : ¬G.graph.Adj v u := by
        intro h
        have hh : u∈n := Finset.mem_filter.mpr ⟨hu,h⟩
        rw [hem] at hh
        exact Finset.notMem_empty u hh
      rw [isolated_factor G hv hiso]
      exact mul_ne_zero (one_add_ne_zero_of_norm_lt_one ((hz v hv).trans_lt hq)) hden
    · have hn1 : n.card=1 := by have := hne.card_pos; omega
      obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hn1
      have hun : u∈n := by rw [hu]; simp
      have hu' := Finset.mem_filter.mp hun
      have hut : u∈t := hu'.1
      have huv : G.graph.Adj v u := hu'.2
      have hiso (w) (hw : w∈t.erase u) : ¬G.graph.Adj u w := by
        intro huw
        have hne' : v≠w := by
          intro hh
          subst w
          exact Finset.notMem_erase v s (Finset.mem_of_mem_erase hw)
        have hsub : ({v,w} : Finset V)⊆s.filter (G.graph.Adj u) := by
          intro k hk
          simp only [Finset.mem_insert,Finset.mem_singleton] at hk
          rcases hk with rfl|rfl
          · exact Finset.mem_filter.mpr ⟨hv,huv.symm⟩
          · exact Finset.mem_filter.mpr ⟨ht (Finset.mem_of_mem_erase hw),huw⟩
        have hcard := (Finset.card_le_card hsub).trans (deg u (ht hut))
        simp [hne'] at hcard
      have hrest : G.partition (t.erase u) (G.shift v z)=G.partition (t.erase u) z := by
        apply G.partition_congr
        intro w hw
        have hnw : ¬G.graph.Adj v w := by
          intro hvw
          have hh : w∈n := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hw,hvw⟩
          rw [hu,Finset.mem_singleton] at hh
          exact (Finset.mem_erase.mp hw).1 hh
        simp [shift,edgeAngle,SimpleGraph.mem_edgeSet,hnw,phase]
      have hdenrest : G.partition (t.erase u) z≠0 :=
        ih _ ((Finset.erase_ssubset hut).trans ht')
          (degree_mono' G deg ((Finset.erase_subset u t).trans ht))
          ((budget.erase G v).erase G u)
          (fun w hw => hz' w (Finset.mem_of_mem_erase hw))
      let θ := G.edgeAngle s(v,u)
      have hθ : |θ|≤B :=
        (Finset.single_le_sum (f := fun w => |G.edgeAngle s(v,w)|)
          (fun w _ => abs_nonneg _) (ht hut)).trans (budget v hv)
      have hsL := Real.sinh_pos_iff.mpr hL
      have hs : |Real.sin (θ/2)|/Real.sinh L<Real.sinh L :=
        (div_lt_iff₀ hsL).mpr ((sine_budget hθ).trans_lt hsmall)
      have hg := mobius_phase_le hL (hz' u hut).le θ
      have hlt : ‖(1+phase θ*z u)/(1+z u)‖<Real.exp L := by
        apply hg.trans_lt
        apply Real.exp_lt_exp.mpr
        simpa only [Real.arsinh_sinh] using Real.arsinh_strictMono hs
      have h1 : 1+z u≠0 := one_add_ne_zero_of_norm_lt_one ((hz' u hut).trans_lt hq)
      have hprod : ‖z v*((1+phase θ*z u)/(1+z u))‖<1 := by
        rw [Complex.norm_mul,hz v hv]
        calc
          _ < Real.exp (-L)*Real.exp L := mul_lt_mul_of_pos_left hlt (Real.exp_pos _)
          _ = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
      have hpair : 1+z u+z v*(1+phase θ*z u)≠0 := by
        have he : 1+z u+z v*(1+phase θ*z u)=
            (1+z v*((1+phase θ*z u)/(1+z u)))*(1+z u) := by
          field_simp [h1] <;> ring
        rw [he]
        exact mul_ne_zero (one_add_ne_zero_of_norm_lt_one hprod) h1
      rw [G.partition_delete hv z,isolated_factor G hut hiso z,
        isolated_factor G hut hiso (G.shift v z),hrest]
      change (1+z u)*G.partition (t.erase u) z+
        z v*((1+phase θ*z u)*G.partition (t.erase u) z)≠0
      rw [show (1+z u)*G.partition (t.erase u) z+
        z v*((1+phase θ*z u)*G.partition (t.erase u) z)=
        (1+z u+z v*(1+phase θ*z u))*G.partition (t.erase u) z by ring]
      exact mul_ne_zero hpair hdenrest

/-- Construct one edge at the attained threshold; the graph has exactly
two vertices, with no padding of its degree or incident load. -/
theorem degree_one_witness {L B : ℝ} (hL : 0<L) (hB : 0≤B)
    (hlarge : Real.sinh L*Real.sinh L≤Real.sin (min B Real.pi/2)) :
    1∈SharpDegree.successfulCaps L B := by
  let M := Real.sinh L*Real.sinh L
  have hsL := Real.sinh_pos_iff.mpr hL
  have hM0 : 0<M := mul_pos hsL hsL
  have hM1 : M≤1 := hlarge.trans (Real.sin_le_one _)
  let t := 2*Real.arcsin M
  have ht0 : 0<t := by dsimp [t]; linarith [Real.arcsin_pos.mpr hM0]
  have htπ : t≤Real.pi := by dsimp [t]; linarith [Real.arcsin_le_pi_div_two M]
  have hs : Real.sin (t/2)=M := by
    rw [show t/2=Real.arcsin M by dsimp [t]; ring]
    exact Real.sin_arcsin (by linarith) hM1
  have htB : t≤B := by
    by_contra! hn
    have hh : min B Real.pi<t := (min_le_left _ _).trans_lt hn
    have hsin := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (show -(Real.pi/2)≤min B Real.pi/2 by
        linarith [le_min hB Real.pi_pos.le,Real.pi_pos])
      (show t/2≤Real.pi/2 by linarith) (show min B Real.pi/2<t/2 by linarith)
    rw [hs] at hsin
    exact (not_lt_of_ge hlarge) hsin
  obtain ⟨m,hm,hgain⟩ := Branching.attained hL ⟨ht0.le,htπ⟩
  let k := (1+phase t*m)/(1+m)
  have hk : ‖k‖=Real.exp L := by
    change ‖k‖=_
    rw [show ‖k‖=Branching.amp L t from hgain]
    unfold Branching.amp
    rw [hs,show M/Real.sinh L=Real.sinh L by dsimp [M]; field_simp [hsL.ne'],
      Real.arsinh_sinh]
  have hk0 : k≠0 := norm_ne_zero_iff.mp (hk.trans_ne (Real.exp_pos _).ne')
  let a := -1/k
  have ha : ‖a‖=Real.exp (-L) := by
    dsimp [a]
    rw [norm_div,norm_neg,norm_one,hk,Real.exp_neg,one_div]
  let P := TreeWitness.leaf a
  let Q := TreeWitness.leaf m
  let T := TreeWitness.graft P Q t
  have hP : TreeWitness.D P=1 ∧ TreeWitness.U P=a := by
    simpa [P,TreeWitness.layer] using TreeWitness.layer_parts P 0 a 0
  have hQ : TreeWitness.D Q=1 ∧ TreeWitness.U Q=m := by
    simpa [Q,TreeWitness.layer] using TreeWitness.layer_parts Q 0 m 0
  have hD : TreeWitness.D T=1+m := by
    dsimp only [T]; rw [TreeWitness.D_graft,hP.1,hQ.1,hQ.2,one_mul]
  have hU : TreeWitness.U T=a*(1+phase t*m) := by
    dsimp only [T]; rw [TreeWitness.U_graft,hP.2,hQ.1,hQ.2]
  have h1 : 1+m≠0 := one_add_ne_zero_of_norm_lt_one
    (hm.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hL)))
  have hzero : T.net.partition Finset.univ T.activity=0 := by
    rw [TreeWitness.partition_eq,hD,hU]
    have hh : k*(1+m)=1+phase t*m := div_mul_cancel₀ _ h1
    rw [← hh,← mul_assoc,show a*k=(-1:ℂ) from div_mul_cancel₀ _ hk0]
    ring
  have hdeg : DegreeLE T.net Finset.univ 1 := by
    intro v _
    rw [← TreeWitness.degree_eq_card T v]
    change TreeWitness.degree (TreeWitness.graft P Q t) v≤1
    rcases v with v|v
    · rw [TreeWitness.degree_graft_left,show TreeWitness.degree P v=0 from TreeWitness.degree_leaf a v]
      split <;> omega
    · rw [TreeWitness.degree_graft_right,show TreeWitness.degree Q v=0 from TreeWitness.degree_leaf m v]
      split <;> omega
  have hz : ∀ v : T.V, ‖T.activity v‖=Real.exp (-L) := by
    rintro (v|v)
    · exact ha
    · exact hm
  have hbudget : T.net.WithinBudget Finset.univ B := by
    intro v _
    change TreeWitness.load T v≤B
    change TreeWitness.load (TreeWitness.graft P Q t) v≤B
    rcases v with v|v
    · rw [TreeWitness.load_graft_left,show TreeWitness.load P v=0 by
          simp [P,TreeWitness.load,TreeWitness.leaf,edgeAngle]]
      split <;> simp [abs_of_nonneg ht0.le,htB,hB]
    · rw [TreeWitness.load_graft_right,show TreeWitness.load Q v=0 by
          simp [Q,TreeWitness.load,TreeWitness.leaf,edgeAngle]]
      split <;> simp [abs_of_nonneg ht0.le,htB,hB]
  exact ⟨by omega,T.V,Finset.univ,T.net,T.activity,hdeg,(fun u _ => hz u),hbudget,hzero⟩

/-- The exceptional attainable boundary at maximum degree one. -/
theorem degree_one_iff {L B : ℝ} (hL : 0<L) (hB : 0≤B) :
    1∈SharpDegree.successfulCaps L B ↔
      Real.sinh L*Real.sinh L≤Real.sin (min B Real.pi/2) := by
  constructor
  · rintro ⟨_,W,s,H,z,deg,hz,budget,hzero⟩
    by_contra! hn
    exact (degree_one_nonvanishing H hL hn deg budget z hz) hzero
  · exact degree_one_witness hL hB

/-- The degree-two maximum has an elementary closed form. -/
theorem degreeMaximum_one {L : ℝ} (hL : 0<L) :
    degreeMaximum L 1=Real.sinh (L/2)^2 := by
  obtain ⟨x,hx,hy,hyx,he,hM,_⟩ := degreeMaximum_attained (d:=1) hL (by norm_num)
  simp only [Nat.cast_one,div_one,one_mul] at he hM
  have hs : Real.sinh (x-(L-x))=0 := by rw [Real.sinh_sub]; linarith only [he]
  have hz : x-(L-x)=0 := Real.sinh_strictMono.injective (hs.trans Real.sinh_zero.symm)
  have hx' : x=L/2 := by linarith
  rw [hM,hx',show L-L/2=L/2 by ring,pow_two]

#print axioms degree_zero_nonvanishing
#print axioms degree_one_iff
#print axioms degreeMaximum_one

#print axioms tangent_envelope
#print axioms degreeMaximum_attained
#print axioms tangent_parameters
#print axioms exact_degree_nonvanishing
#print axioms exact_cap_iff
#print axioms strict_gain
#print axioms strict_padded_product
#print axioms strict_twist_product_at
#print axioms affine_controlled
end
end RelationalCompatibility.ExactDegree
