import Positive
import Growth

/-!
# The two different maximum scales in (46)
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.

The conditional result uses the two explicitly named sequence estimates
(53), (62).  The full-interval result at t = L uses only the finite
packet estimates from §4 and has no such inputs.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

def level (α : ℝ) (t : ℕ) := ⌊α * Real.logb 2 (t:ℝ)⌋₊
def peakConstant (r : ℝ) := Real.log 2 / (-Real.log r)

lemma peak_constant_q : peakConstant q = peakScale := by
  rw [peakConstant,← scale_eq,peakScale,Real.logb]
  change Real.log 2 / scale = 1 / (scale / Real.log 2)
  rw [one_div,inv_div]

lemma peak_constant_half : peakConstant (1/2) = 1 := by
  rw [peakConstant,Real.log_div one_ne_zero (by norm_num),Real.log_one,zero_sub,
    neg_neg,div_self log2_pos.ne']

lemma peak_constant_pos {r : ℝ} (hr : 0 < r) (hr' : r < 1) : 0 < peakConstant r :=
  div_pos log2_pos (neg_pos.mpr (Real.log_neg hr hr'))

lemma level_argument (α : ℝ) (t : ℕ) :
    α * Real.logb 2 (t:ℝ) = (α/Real.log 2) * Real.log (t:ℝ) := by
  rw [Real.logb]; ring

lemma log_nat_atTop : Tendsto (fun t : ℕ => Real.log (t:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma level_atTop {α : ℝ} (hα : 0 < α) : Tendsto (level α) atTop atTop := by
  have h := log_nat_atTop.const_mul_atTop (div_pos hα log2_pos)
  refine tendsto_atTop.2 ?_
  intro j
  filter_upwards [h.eventually (eventually_ge_atTop (j:ℝ))] with t ht
  unfold level
  rw [level_argument]
  exact Nat.le_floor ht

lemma level_narrow {α : ℝ} (hα : 0 < α) :
    ∀ᶠ t : ℕ in atTop, Narrow (level α t) (t+1) := by
  let c := α / Real.log 2
  have hc : 0 < c := div_pos hα log2_pos
  have hd : 0 < 1/(1000000*α) := by positivity
  filter_upwards [(level_atTop hα).eventually (eventually_ge_atTop 2),
    absorb_linear hd, eventually_ge_atTop 1] with t hm ht hpos
  have hl : 0 < (t:ℝ) := by exact_mod_cast hpos
  have hlog := Real.log_le_log hl ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans ht)
  rw [two,Real.log_exp] at hlog
  have h₀ : 0 ≤ Real.log (t:ℝ) :=
    Real.log_nonneg (by exact_mod_cast hpos)
  have h₁ : (level α t:ℝ) ≤ c * Real.log (t:ℝ) := by
    rw [level,level_argument]; exact Nat.floor_le (mul_nonneg hc.le h₀)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hlog hc.le)
  have hh : (1000000:ℝ)*level α t ≤ t := by
    have he : c * (1/(1000000*α)*t*Real.log 2) = (t:ℝ)/1000000 := by
      have hp := log2_pos
      unfold c
      field_simp <;> ring
    rw [he] at h₂
    linarith
  have hnat : 1000000*level α t ≤ t := by exact_mod_cast hh
  exact ⟨hm,by omega⟩

lemma level_log_bounds {r α : ℝ} (hr : 0 < r) (hr' : r < 1) (hα : 0 < α)
    {t : ℕ} (ht : 1 ≤ t) :
    let b := 1-(α/Real.log 2)*(-Real.log r)
    b * Real.log (t:ℝ) ≤ Real.log ((t:ℝ)*r^(level α t)) ∧
    Real.log ((t:ℝ)*r^(level α t)) ≤ b * Real.log (t:ℝ) - Real.log r := by
  have hp : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hl := Real.log_nonneg hp
  have hn := Real.log_neg hr hr'
  have h₁ : (level α t:ℝ) ≤ (α/Real.log 2)*Real.log (t:ℝ) := by
    rw [level,level_argument]
    exact Nat.floor_le (mul_nonneg (div_pos hα log2_pos).le hl)
  have h₂ : (α/Real.log 2)*Real.log (t:ℝ) < (level α t:ℝ)+1 := by
    rw [level,level_argument]; exact Nat.lt_floor_add_one _
  dsimp only
  rw [Real.log_mul (by linarith : (t:ℝ) ≠ 0) (pow_pos hr _).ne',Real.log_pow]
  constructor <;> linarith [mul_le_mul_of_nonpos_right h₁ hn.le,
    mul_le_mul_of_nonpos_right h₂.le hn.le]

lemma level_above {r α : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hα : peakConstant r < α) :
    Tendsto (fun t : ℕ => (t:ℝ)*r^(level α t)) atTop (𝓝 0) := by
  have hpos := (peak_constant_pos hr hr').trans hα
  let b := (α/Real.log 2)*(-Real.log r)-1
  have hb : 0 < b := by
    have hd := neg_pos.mpr (Real.log_neg hr hr')
    have h₀ := (div_lt_iff₀ hd).mp hα
    unfold b
    rw [sub_pos, div_mul_eq_mul_div,lt_div_iff₀ log2_pos]
    linarith
  have hlog : Tendsto (fun t : ℕ => Real.log ((t:ℝ)*r^(level α t))) atTop atBot := by
    refine tendsto_atBot.2 ?_
    intro B₀
    filter_upwards [(log_nat_atTop.const_mul_atTop hb).eventually
      (eventually_ge_atTop (-Real.log r-B₀)),eventually_ge_atTop 1] with t ht ht'
    have hu := (level_log_bounds hr hr' hpos ht').2
    change -Real.log r-B₀ ≤ b*Real.log (t:ℝ) at ht
    unfold b at ht
    linarith
  refine (Real.tendsto_exp_atBot.comp hlog).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  exact Real.exp_log (by positivity)

lemma level_below {r α : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hα : 0 < α) (ha : α < peakConstant r) :
    Tendsto (fun t : ℕ => (t:ℝ)*r^(level α t) / ((level α t:ℝ)+1)) atTop atTop := by
  let c := α/Real.log 2
  let b := 1-c*(-Real.log r)
  have hc : 0 < c := div_pos hα log2_pos
  have hb : 0 < b := by
    have hd := neg_pos.mpr (Real.log_neg hr hr')
    have h₀ := (lt_div_iff₀ hd).mp ha
    unfold b c
    rw [sub_pos,div_mul_eq_mul_div,div_lt_iff₀ log2_pos]
    linarith
  have hd : 0 < b^2/(4*(c+1)) := by positivity
  refine tendsto_atTop_mono' atTop ?_ (log_nat_atTop.const_mul_atTop hd)
  filter_upwards [log_nat_atTop.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with t ht ht'
  let y := Real.log (t:ℝ)
  have hy : 1 ≤ y := ht
  have hpos : 0 < y := zero_lt_one.trans_le hy
  have h₀ : (level α t:ℝ) ≤ c*y := by
    rw [level,level_argument]
    exact Nat.floor_le (mul_pos hc hpos).le
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast ht'
  have h₁ : Real.exp (b*y) ≤ (t:ℝ)*r^(level α t) :=
    (Real.le_log_iff_exp_le (mul_pos ht0 (pow_pos hr _))).mp (level_log_bounds hr hr' hα ht').1
  change b^2/(4*(c+1))*y ≤ _
  rw [le_div_iff₀ (by positivity : 0 < (level α t:ℝ)+1)]
  calc
    _ ≤ b^2/(4*(c+1))*y*((c+1)*y) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_pos hd hpos).le
    _ = (b*y/2)^2 := by field_simp <;> ring
    _ ≤ Real.exp ((↑(2:ℕ):ℝ)*(b*y/2)) := exp_monomial _ (by positivity) _
    _ = Real.exp (b*y) := by congr 1; push_cast; ring
    _ ≤ _ := h₁

/-! ## The lower and upper threshold tests in the survivor sample -/

lemma power_below {t m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop)
    (hg : Tendsto (fun X => (t X:ℝ)*q^(m X)/((m X:ℝ)+1)) atTop atTop) :
    Tendsto (fun X => (criticalR (m X) 0/R)^(t X)) atTop (𝓝 0) := by
  have hθ := theta_pos
  have hsmall := (tendsto_pow_const_mul_const_pow_of_lt_one 2 q_pos.le q_lt_one).comp hm
  have hp : 0 < 1/(128*(1+theta)) := by positivity
  have hneg : Tendsto (fun X =>
      (t X:ℝ)*Real.log (criticalR (m X) 0/R)) atTop atBot := by
    refine tendsto_atBot.2 ?_
    intro A
    filter_upwards [hm.eventually critical_log_expansion,hm.eventually (eventually_ge_atTop 3),
      hsmall.eventually (gt_mem_nhds hp),hg.eventually (eventually_ge_atTop (-A*(2*(1+theta))))]
      with X hex h3 hs hgX
    have hq := pow_pos q_pos (m X)
    have h' := (abs_le.mp (hex 0 ⟨h3,le_rfl,zero_le_one⟩)).2
    rw [sub_zero,one_mul] at h'
    have hs' : (m X:ℝ)^2*q^(m X) ≤ 1/(128*(1+theta)) := le_of_lt hs
    have hbound : Real.log (criticalR (m X) 0/R) ≤ -(q^(m X)/(2*(1+theta))) := by
      have hle := mul_le_mul_of_nonneg_right hs' hq.le
      have e : 1/(128*(1+theta))*q^(m X) = (q^(m X)/(1+theta))/128 := by ring
      have e' : q^(m X)/(2*(1+theta)) = (q^(m X)/(1+theta))/2 := by ring
      rw [e] at hle
      rw [e']
      linarith
    have h₁ : -A*(2*(1+theta)) ≤ (t X:ℝ)*q^(m X) :=
      hgX.trans (div_le_self (by positivity) (by
        linarith [(Nat.cast_nonneg (m X) : 0 ≤ (m X:ℝ))]))
    have h₂ := (le_div_iff₀ (show 0 < 2*(1+theta) by positivity)).mpr h₁
    have h₃ := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg (t X) : 0 ≤ (t X:ℝ))
    rw [mul_neg, ← mul_div_assoc] at h₃
    linarith
  refine (Real.tendsto_exp_atBot.comp hneg).congr' (Eventually.of_forall fun X => ?_)
  change Real.exp ((t X:ℝ)*Real.log (criticalR (m X) 0/R)) = _
  rw [Real.exp_nat_mul,Real.exp_log (div_pos (criticalR_pos _ _) R_pos)]

/-- Only the two parameter sequences bracketing the threshold will
    be used at any chosen tolerance. These inputs do not assert a law
    for maxima. -/
def PeakInputs (a t : ℕ → ℕ) : Prop :=
  ∀ α : ℝ, 0 < α →
    ReferenceRatio t (fun X => level α (t X)) ∧
    WeightedTransfer a t (fun X => level α (t X))

lemma peak_above {a t : ℕ → ℕ} (ha : ∀ X, 0 < a X) (ht : Tendsto t atTop atTop)
    (h : PeakInputs a t) {α : ℝ} (hα : peakScale < α) :
    Tendsto (fun X => lowProbability (a X) X (t X) (level α (t X))) atTop (𝓝 1) := by
  rw [← peak_constant_q] at hα
  have hp := (peak_constant_pos q_pos q_lt_one).trans hα
  obtain ⟨h53,h62⟩ := h α hp
  have hi : Tendsto (fun X => intensity (t X) (level α (t X))) atTop (𝓝 0) := by
    simpa only [intensity,Function.comp_apply,zero_div] using
      (((level_above q_pos q_lt_one hα).comp ht).div_const (1+theta))
  simpa only [neg_zero,Real.exp_zero] using peak_limit_of_inputs ha ht hi h53 h62

lemma peak_below {a t : ℕ → ℕ} (ha : ∀ X, 0 < a X) (ht : Tendsto t atTop atTop)
    (h : PeakInputs a t) {α : ℝ} (hα : 0 < α) (hl : α < peakScale) :
    Tendsto (fun X => lowProbability (a X) X (t X) (level α (t X))) atTop (𝓝 0) := by
  rw [← peak_constant_q] at hl
  obtain ⟨h53,h62⟩ := h α hα
  let m := fun X => level α (t X)
  have hm : Tendsto m atTop atTop := (level_atTop hα).comp ht
  have hg := (level_below q_pos q_lt_one hα hl).comp ht
  have hp := power_below (m:=m) (t:=t) hm hg
  have hh := (pgf_relative (u:=0) h53 h62 le_rfl zero_le_one).mul hp
  rw [mul_zero] at hh
  refine hh.congr' (Eventually.of_forall fun X => ?_)
  change survivorPGF (a X) X (t X) (m X) 0 / (criticalR (m X) 0/R)^(t X) *
    (criticalR (m X) 0/R)^(t X) = _
  rw [div_mul_cancel₀ _ (pow_pos (div_pos (criticalR_pos _ _) R_pos) _).ne',pgf_zero (ha X)]

def peakCDF (E : Finset ℕ) (t m : ℕ) :=
  (((E.filter fun x => peak t x ≤ m).card):ℝ) / E.card

def peakError (E : Finset ℕ) (t : ℕ) (c ε : ℝ) :=
  (((E.filter fun x => ε < |(peak t x:ℝ)/Real.logb 2 (t:ℝ) - c|).card):ℝ) / E.card

lemma peak_event_cover (E : Finset ℕ) {t : ℕ} (ht : 1 < t)
    {c α β ε : ℝ} (hl : c-ε ≤ α) (hu : β ≤ c+ε) (hp : 0 < β) :
    peakError E t c ε ≤ peakCDF E t (level α t) + 1 - peakCDF E t (level β t) := by
  let D := Real.logb 2 (t:ℝ)
  have hd : 0 < D := div_pos (Real.log_pos (by exact_mod_cast ht)) log2_pos
  let A := E.filter fun x => peak t x ≤ level α t
  let B' := E.filter fun x => peak t x ≤ level β t
  let S := E.filter fun x => ε < |(peak t x:ℝ)/D - c|
  have hs : S ⊆ A ∪ (E \ B') := by
    intro x hx
    obtain ⟨hx,hbad⟩ := Finset.mem_filter.mp hx
    by_cases h₁ : peak t x ≤ level α t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h₁⟩)
    apply Finset.mem_union_right
    refine Finset.mem_sdiff.mpr ⟨hx,?_⟩
    intro hB
    have h₂ : peak t x ≤ level β t := (Finset.mem_filter.mp hB).2
    have h₃ : (peak t x:ℝ) ≤ β*D :=
      (show (peak t x:ℝ) ≤ (level β t:ℝ) by exact_mod_cast h₂).trans
        (Nat.floor_le (mul_pos hp hd).le)
    have h₄ : α*D < (peak t x:ℝ) := by
      by_contra! h
      exact h₁ (Nat.le_floor h)
    have h₅ := (div_le_iff₀ hd).mpr h₃
    have h₆ := (lt_div_iff₀ hd).mpr h₄
    exact (not_lt_of_ge (abs_le.mpr ⟨by linarith,by linarith⟩)) hbad
  have he : B' ⊆ E := Finset.filter_subset _ _
  have hn := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hcard := Finset.card_sdiff_add_card_eq_card he
  have hr : (S.card:ℝ)+(B'.card:ℝ) ≤ (A.card:ℝ)+E.card := by
    exact_mod_cast (show S.card+B'.card ≤ A.card+E.card by omega)
  change (S.card:ℝ)/E.card ≤ (A.card:ℝ)/E.card + 1 - (B'.card:ℝ)/E.card
  by_cases h0 : E.card=0
  · simp [h0]
  have hd' : 0 < (E.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  rw [le_sub_iff_add_le, ← add_div,← div_self hd'.ne', ← add_div]
  exact div_le_div_of_nonneg_right hr hd'.le

lemma peak_squeeze (E : ℕ → Finset ℕ) (t : ℕ → ℕ) (ht : Tendsto t atTop atTop)
    (c : ℝ) (hc : 0 < c)
    (hl : ∀ α : ℝ, 0 < α → α < c →
      Tendsto (fun X => peakCDF (E X) (t X) (level α (t X))) atTop (𝓝 0))
    (hu : ∀ β : ℝ, c < β →
      Tendsto (fun X => peakCDF (E X) (t X) (level β (t X))) atTop (𝓝 1))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun X => peakError (E X) (t X) c ε) atTop (𝓝 0) := by
  let d := min (ε/2) (c/2)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hd₁ : d ≤ ε/2 := min_le_left _ _
  have hd₂ : d ≤ c/2 := min_le_right _ _
  have h₁ := hl (c-d) (by linarith) (by linarith)
  have h₂ := hu (c+d) (by linarith)
  have hh := (h₁.add_const 1).sub h₂
  rw [zero_add,sub_self] at hh
  refine squeeze_zero' (Eventually.of_forall fun X => by unfold peakError; positivity) ?_ hh
  filter_upwards [ht.eventually_gt_atTop 1] with X hX
  exact peak_event_cover (E X) hX (by linarith) (by linarith) (by linarith)

/-- The first row of (46), conditional on the indicated two estimates. -/
theorem survivor_peak_of_inputs {a t : ℕ → ℕ} (ha : ∀ X, 0 < a X)
    (ht : Tendsto t atTop atTop) (h : PeakInputs a t) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun X => peakError (survivors (a X) X (t X)) (t X) peakScale ε) atTop (𝓝 0) :=
  peak_squeeze (fun X => survivors (a X) X (t X)) t ht peakScale
    (by rw [← peak_constant_q]; exact peak_constant_pos q_pos q_lt_one)
    (fun _ hp hl => peak_below ha ht h hp hl)
    (fun _ hu => peak_above ha ht h hu) ε hε

/-! ## Full intervals, including the final observation t = L -/

lemma all_peak_CDF {a : ℕ} (ha : 0 < a) (X t m : ℕ) :
    peakCDF (interval a X) t m = (B a X (t+1) (m+1):ℝ)/X := by
  have he : (interval a X).filter (fun x => peak t x ≤ m) = waitingSet a X (t+1) (m+1) := by
    ext x
    rw [waitingSet,Finset.mem_filter,Finset.mem_filter,waiting_succ_iff]
    by_cases hx : x ∈ interval a X
    · rw [peak_iff (ha.trans_le (mem_interval.mp hx).1)]
    · simp [hx]
  rw [peakCDF,he,card_interval,B]

lemma waitingMass_le_one {m : ℕ} (hm : 0 < m) (r : ℕ) : waitingMass m r ≤ 1 := by
  calc
    _ ≤ ∑ h ∈ Finset.range (m+1), fair (h+1) := by
      unfold waitingMass
      refine Finset.sum_le_sum ?_
      intro h _
      exact mul_le_of_le_one_right (fair_pos _).le
        ((renewal_bounds hm _).2.trans (pow_le_one₀ (root_pos m).le (root_lt_one hm).le))
    _ ≤ _ := by rw [fair_sum]; exact sub_le_self _ (fair_pos _).le

lemma root_gap_lower {m : ℕ} (hm : 0 < m) :
    fair m / ((m:ℝ)+1) ≤ 1-omegaM m := by
  have hp := root_pos m
  have hu := root_lt_one hm
  have he : omegaM m^(m+1) ≤ 1-fair m := by
    calc
      _ = ∑ i ∈ Finset.range m, omegaM m^(m+1)*tileProb m (i+1) := by
        rw [← Finset.mul_sum,paper_eq_eight hm,mul_one]
      _ ≤ ∑ i ∈ Finset.range m, fair (i+1) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        have hl := Finset.mem_range.mp hi
        have hb : fair (i+1) = omegaM m^(i+1+1)*tileProb m (i+1) := by
          rw [tileProb,atRoot,mul_div_cancel₀ _ (pow_pos hp _).ne']
        rw [hb]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le hu.le (by omega))
          (prob_pos m _).le
      _ = _ := fair_sum m
  have hb := one_add_mul_le_pow (show -2 ≤ omegaM m-1 by linarith) (m+1)
  rw [show 1+(omegaM m-1) = omegaM m by ring,Nat.cast_succ] at hb
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

lemma fair_mass_below {α : ℝ} (hα : 0 < α) (hl : α < 1) :
    Tendsto (fun t => waitingMass (level α t) (t+1)) atTop (𝓝 0) := by
  have hg : Tendsto (fun t => (t:ℝ)*fair (level α t)/((level α t:ℝ)+1)) atTop atTop :=
    level_below (by norm_num : (0:ℝ) < 1/2) (by norm_num) hα (by rw [peak_constant_half];exact hl)
  have hn : Tendsto (fun t => -((t:ℝ)*fair (level α t)/((level α t:ℝ)+1))) atTop atBot := by
    refine tendsto_atBot.2 ?_
    intro a
    filter_upwards [hg.eventually (eventually_ge_atTop (-a))] with t ht
    exact neg_le.mp ht
  have h0 := (Real.tendsto_exp_atBot.comp hn).const_mul 2
  rw [mul_zero] at h0
  have hm := (level_atTop hα).eventually (eventually_ge_atTop 2)
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [hm] with t ht
    exact (div_nonneg (pow_pos (root_pos _) _).le (by norm_num)).trans (waiting_scale ht _).1
  filter_upwards [hm] with t ht
  let m := level α t
  have hm' : 0 < m := by change 2 ≤ m at ht;omega
  have hp := root_pos m
  have hR : omegaM m ≤ Real.exp (-(fair m / ((m:ℝ)+1))) := by
    linarith [root_gap_lower hm',Real.add_one_le_exp (-(fair m / ((m:ℝ)+1)))]
  refine (waiting_scale ht (t+1)).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  change omegaM m^(t+1) ≤ Real.exp (-((t:ℝ)*fair m/((m:ℝ)+1)))
  calc
    _ ≤ omegaM m^t := pow_le_pow_of_le_one hp.le (root_lt_one hm').le (by omega)
    _ ≤ (Real.exp (-(fair m / ((m:ℝ)+1))))^t := pow_le_pow_left₀ hp.le hR _
    _ = _ := by rw [← Real.exp_nat_mul,mul_neg,← mul_div_assoc]

lemma fair_mass_above {α : ℝ} (hu : 1 < α) :
    Tendsto (fun t => waitingMass (level α t) (t+1)) atTop (𝓝 1) := by
  have hα := zero_lt_one.trans hu
  have h₀ : Tendsto (fun t => (t:ℝ)*fair (level α t)) atTop (𝓝 0) :=
    level_above (by norm_num : (0:ℝ) < 1/2) (by norm_num) (by rw [peak_constant_half];exact hu)
  have h₁ : Tendsto (fun t => 1-3*((t:ℝ)*fair (level α t))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub (h₀.const_mul 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have hh := initial_union_bound (level α t) (t+1)
    rw [Nat.cast_succ] at hh
    have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
    linarith [mul_le_mul_of_nonneg_right ht' (fair_pos (level α t)).le]
  · filter_upwards [(level_atTop hα).eventually_gt_atTop 0] with t ht
    exact waitingMass_le_one ht _

lemma horizon_succ_packet_error {α : ℝ} (hα : 0 < α) :
    ∀ᶠ X : ℕ in atTop, ∀ a : ℕ,
      let t := horizon X
      let m := level α t
      |(B a X (t+1) (m+1):ℝ)/X - waitingMass m (t+1)| ≤
        12*two (-0.199*(t:ℝ)) := by
  have hf : Tendsto (fun X => horizon X + 1) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro n
    filter_upwards [eventually_large n] with X hX
    exact hX.trans (Nat.le_succ _)
  filter_upwards [horizon_atTop.eventually (level_narrow hα),
    hf.eventually (absorb_linear (by norm_num : (0:ℝ) < 0.071)),eventually_large 1]
    with X hm hg ht
  intro a
  let t := horizon X
  let m := level α t
  have hB := B_rounding a X m (t+1) (Nat.succ_pos _)
  have hu := horizon_bounds (X:=X) ht rfl
  have hx : 0 < (X:ℝ) := by exact_mod_cast hu.2.2
  have h2 : two (t:ℝ) ≤ 2*X := by rw [two_nat];exact_mod_cast hu.2.1
  have hl : (m:ℝ) ≤ ((t+1:ℕ):ℝ) := by exact_mod_cast hm.lt.le
  have hh : (m:ℝ)+1 ≤ two (0.071*((t+1:ℕ):ℝ)) :=
    (add_le_add hl le_rfl).trans hg
  have hc : ((packets m (t+1)).card:ℝ) ≤ 3*two (0.801*((t+1:ℕ):ℝ)) := by
    refine (packet_count hm).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left hh (two_pos _).le) le_rfl).trans ?_
    rw [← two_add, show 0.73*((t+1:ℕ):ℝ)+0.071*((t+1:ℕ):ℝ)=0.801*((t+1:ℕ):ℝ) by ring]
    exact le_of_eq (by ring)
  have h3 : two (0.801*((t+1:ℕ):ℝ)) ≤ two (-0.199*(t:ℝ)) * (2*X)*2 := by
    calc
      _ ≤ two (-0.199*(t:ℝ)+(t:ℝ)+1) :=
        two_mono (by rw [Nat.cast_succ];linarith)
      _ = two (-0.199*(t:ℝ)) * two (t:ℝ)*2 := by rw [two_add,two_add,two_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2
        (two_pos _).le) (by norm_num)
  have he : (B a X (t+1) (m+1):ℝ)/X - waitingMass m (t+1) =
      ((B a X (t+1) (m+1):ℝ)-(X:ℝ)*waitingMass m (t+1))/X := by field_simp <;> ring
  change |(B a X (t+1) (m+1):ℝ)/X - waitingMass m (t+1)| ≤ 12*two (-0.199*(t:ℝ))
  rw [he,abs_div,abs_of_pos hx,div_le_iff₀ hx]
  exact (hB.trans hc).trans (by linarith)

lemma full_peak_level {α c : ℝ} (hα : 0 < α) (a : ℕ → ℕ) (ha : ∀ X, 0 < a X)
    (hlim : Tendsto (fun t => waitingMass (level α t) (t+1)) atTop (𝓝 c)) :
    Tendsto (fun X => peakCDF (interval (a X) X) (horizon X) (level α (horizon X)))
      atTop (𝓝 c) := by
  have hh := ((two_tends_zero (show (0:ℝ) < 0.199 by norm_num)).comp horizon_atTop).const_mul 12
  rw [mul_zero] at hh
  have h0 := hlim.comp horizon_atTop
  have h₁ := h0.sub hh
  have h₂ := h0.add hh
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [horizon_succ_packet_error hα] with X he
    rw [all_peak_CDF (ha X)]
    have hl := (abs_le.mp (he (a X))).1
    simp only [Function.comp_apply] at *
    linarith
  · filter_upwards [horizon_succ_packet_error hα] with X he
    rw [all_peak_CDF (ha X)]
    have hu := (abs_le.mp (he (a X))).2
    simp only [Function.comp_apply] at *
    linarith

/-- The second row of (46) at t=L, including j=L. This special case
    requires neither ReferenceRatio nor WeightedTransfer. -/
theorem all_peak_at_L (a : ℕ → ℕ) (ha : ∀ X, 0 < a X)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun X => peakError (interval (a X) X) (horizon X) 1 ε) atTop (𝓝 0) :=
  peak_squeeze (fun X => interval (a X) X) horizon horizon_atTop 1 one_pos
    (fun _ hp hl => full_peak_level hp a ha (fair_mass_below hp hl))
    (fun _ hu => full_peak_level (zero_lt_one.trans hu) a ha (fair_mass_above hu)) ε hε

end Hailstone
end
