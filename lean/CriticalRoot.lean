import Renewal

/-!
# The zero-drift parameter in §14 and the expansion in §19
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.
The cap equation is written after division by z.  The identity
balance_closed puts it back in the geometric-series form of the text.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

def Admissible (m : ℕ) (u : ℝ) : Prop := 3 ≤ m ∧ 0 ≤ u ∧ u ≤ 1

def freeBalance (z : ℝ) := (1/(1-z)) * (1/(1-z)-theta)
def capBalance (m : ℕ) (z : ℝ) :=
  ∑ i ∈ Finset.range m, ((i:ℝ)+1-theta)*z^i
def balance (m : ℕ) (u z : ℝ) :=
  u*freeBalance z + (1-u)*capBalance m z

def partitionZ (m : ℕ) (u z : ℝ) := z/(1-z)*(1-(1-u)*z^m)
def criticalMean (m : ℕ) (u z : ℝ) :=
  1/(1-z) - (m:ℝ)*(1-u)*z^m/(1-(1-u)*z^m)

lemma q_formula : 1/(1-q) = theta := by
  have hp : 1-q = p := by linarith [pq]
  rw [hp,p,one_div,one_div,inv_inv]

lemma q_lower : 1/3 < q := by
  have ht : (3:ℝ)/2 < theta := theta_bounds.1
  have hp := mul_lt_mul_of_pos_left ht p_pos
  linarith [ptheta,pq]

lemma balance_tail {z : ℝ} (hz : z < 1) (m : ℕ) :
    freeBalance z - capBalance m z =
      z^m*(freeBalance z+(m:ℝ)/(1-z)) := by
  have hn : 1-z ≠ 0 := by linarith
  induction m with
  | zero => simp [capBalance]
  | succ m ih =>
    have he : capBalance (m+1) z = capBalance m z + ((m:ℝ)+1-theta)*z^m :=
      Finset.sum_range_succ _ _
    rw [he, ← sub_sub, ih, pow_succ,Nat.cast_succ]
    unfold freeBalance
    field_simp <;> ring

lemma balance_closed {z : ℝ} (hz : z < 1) (m : ℕ) (u : ℝ) :
    balance m u z =
      (1/(1-z))*((1/(1-z)-theta)*(1-(1-u)*z^m) - (m:ℝ)*(1-u)*z^m) := by
  have he := balance_tail hz m
  have hcap : capBalance m z =
      freeBalance z - z^m*(freeBalance z+(m:ℝ)/(1-z)) := by linarith
  rw [balance,hcap,freeBalance]
  ring

lemma balance_zero_iff {m : ℕ} {u z : ℝ} (hz : z < 1)
    (hh : (1-u)*z^m < 1) :
    balance m u z = 0 ↔ criticalMean m u z = theta := by
  have hn : 0 < 1-z := by linarith
  have hh' : 0 < 1-(1-u)*z^m := by linarith
  rw [balance_closed hz, mul_eq_zero, or_iff_right (one_div_ne_zero hn.ne'), criticalMean]
  constructor
  · intro h
    have he : 1/(1-z)-theta = (m:ℝ)*(1-u)*z^m/(1-(1-u)*z^m) :=
      (eq_div_iff hh'.ne').mpr (sub_eq_zero.mp h)
    linarith
  · intro h
    have he : 1/(1-z)-theta = (m:ℝ)*(1-u)*z^m/(1-(1-u)*z^m) := by linarith
    exact sub_eq_zero.mpr ((eq_div_iff hh'.ne').mp he)

lemma cap_increasing {m : ℕ} (hm : 2 ≤ m) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    capBalance m x < capBalance m y := by
  unfold capBalance
  apply Finset.sum_lt_sum
  · intro i _
    cases i with
    | zero => simp
    | succ i =>
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy.le _) ?_
      rw [Nat.cast_succ]
      linarith [theta_bounds.2, (Nat.cast_nonneg i : 0 ≤ (i:ℝ))]
  · refine ⟨1,Finset.mem_range.mpr (by omega),?_⟩
    rw [pow_one,pow_one,Nat.cast_one]
    exact mul_lt_mul_of_pos_left hxy (by linarith [theta_bounds.2])

lemma free_increasing {x y : ℝ} (hx : 0 < x) (hy : y < 1) (hxy : x < y) :
    freeBalance x < freeBalance y := by
  have h : 1/(1-x) < 1/(1-y) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hl : 1 < 1/(1-x) := (one_lt_div (by linarith)).mpr (by linarith)
  have hp : 0 < 1/(1-x)+1/(1-y)-theta := by linarith [theta_bounds.2]
  unfold freeBalance
  linarith [mul_pos (sub_pos.mpr h) hp]

lemma balance_increasing {m : ℕ} {u x y : ℝ} (ha : Admissible m u)
    (hx : 0 < x) (hy : y < 1) (hxy : x < y) :
    balance m u x < balance m u y := by
  have hf := free_increasing hx hy hxy
  have hc := cap_increasing (m:=m) (by have := ha.1; omega) hx hxy
  unfold balance
  rcases ha.2.1.eq_or_lt with h|h
  · rw [← h]; simpa using hc
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hf h)
      (mul_le_mul_of_nonneg_left hc.le (sub_nonneg.mpr ha.2.2))

lemma balance_continuous (m : ℕ) (u : ℝ) {z : ℝ} (hz : z < 1) :
    ContinuousAt (balance m u) z := by
  have hn : 1-z ≠ 0 := by linarith
  have hc : ContinuousAt (capBalance m) z := by
    unfold capBalance
    fun_prop
  have hf : ContinuousAt freeBalance z := by
    unfold freeBalance
    fun_prop (disch := assumption)
  exact (continuousAt_const.mul hf).add (continuousAt_const.mul hc)

lemma cap_step {m : ℕ} (hm : 2 ≤ m) {z : ℝ} (hz : 0 < z) :
    capBalance m z ≤ capBalance (m+1) z := by
  have hh : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  unfold capBalance
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right (mul_nonneg (by linarith [theta_bounds.2]) (pow_pos hz _).le)

lemma cap_lower {m n : ℕ} (hm : 2 ≤ m) (hn : m ≤ n) {z : ℝ} (hz : 0 < z) :
    capBalance m z ≤ capBalance n z := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih => exact ih.trans (cap_step (hm.trans h) hz)

lemma balance_at_q {m : ℕ} {u : ℝ} (ha : Admissible m u) : balance m u q ≤ 0 := by
  rw [balance_closed q_lt_one,q_formula,sub_self,zero_mul,zero_sub]
  have hh : 0 ≤ 1-u := sub_nonneg.mpr ha.2.2
  have hq := q_pos
  exact mul_nonpos_of_nonneg_of_nonpos theta_pos.le (neg_nonpos.mpr (by positivity))

lemma cap_three : 0 < capBalance 3 0.513 := by
  norm_num [capBalance, Finset.sum_range_succ]
  <;> linarith [theta_fine.2]

lemma cap_four : 0 < capBalance 4 0.45 := by
  norm_num [capBalance, Finset.sum_range_succ]
  <;> linarith [theta_fine.2]

lemma balance_positive {m : ℕ} {u z : ℝ} (ha : Admissible m u)
    (hq : q < z) (hz : z < 1) (hc : 0 < capBalance m z) :
    0 < balance m u z := by
  have hf : 0 < freeBalance z := by
    have he : freeBalance q = 0 := by rw [freeBalance,q_formula,sub_self,mul_zero]
    rw [← he]
    exact free_increasing q_pos hz hq
  unfold balance
  rcases ha.2.1.eq_or_lt with h|h
  · rw [← h]
    simpa using hc
  · exact add_pos_of_pos_of_nonneg (mul_pos h hf)
      (mul_nonneg (sub_nonneg.mpr ha.2.2) hc.le)

lemma balance_upper {m : ℕ} {u : ℝ} (ha : Admissible m u) :
    0 < balance m u 0.513 :=
  balance_positive ha (by linarith [q_lt_half]) (by norm_num)
    (cap_three.trans_le (cap_lower (by decide) ha.1 (by norm_num)))

theorem critical_root_exists {m : ℕ} {u : ℝ} (ha : Admissible m u) :
    ∃! z : ℝ, 0 < z ∧ z < 1 ∧ balance m u z = 0 := by
  have hq : q ≤ 0.513 := by linarith [q_lt_half]
  have hc : ContinuousOn (balance m u) (Set.Icc q 0.513) := by
    intro z hz
    exact (balance_continuous m u (by linarith [hz.2])).continuousWithinAt
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hq hc
    (show (0:ℝ) ∈ Set.Icc (balance m u q) (balance m u 0.513)
      from ⟨balance_at_q ha,(balance_upper ha).le⟩)
  have hp := q_pos.trans_le hz.1
  have hl : z < 1 := by linarith [hz.2]
  refine ⟨z,⟨hp,hl,he⟩,?_⟩
  rintro w ⟨hw,hw',he'⟩
  rcases lt_trichotomy w z with h|h|h
  · linarith [balance_increasing ha hw hl h]
  · exact h
  · linarith [balance_increasing ha hp hw' h]

def rootZ (m : ℕ) (u : ℝ) :=
  if h : Admissible m u then Classical.choose (critical_root_exists h).exists else q

lemma critical_spec {m : ℕ} {u : ℝ} (ha : Admissible m u) :
    0 < rootZ m u ∧ rootZ m u < 1 ∧ balance m u (rootZ m u) = 0 := by
  rw [rootZ,dif_pos ha]
  exact Classical.choose_spec (critical_root_exists ha).exists

lemma critical_bounds {m : ℕ} {u : ℝ} (ha : Admissible m u) :
    q ≤ rootZ m u ∧ rootZ m u < 0.513 := by
  obtain ⟨hp,hu,he⟩ := critical_spec ha
  constructor
  · by_contra! h
    linarith [balance_at_q ha,balance_increasing ha hp q_lt_one h]
  · by_contra! h
    rcases h.eq_or_lt with h|h
    · rw [← h] at he
      linarith [balance_upper ha]
    · linarith [balance_upper ha,balance_increasing ha (by norm_num) hu h]

/-! ## Perturbing the critical root around q = z∞ -/

lemma cap_power {m : ℕ} {u : ℝ} (ha : Admissible m u) :
    rootZ m u ^ m ≤ 1/2 := by
  have hz := (critical_spec ha).1
  have hu := (critical_bounds ha).2
  have hm := ha.1
  calc
    _ ≤ (0.513:ℝ)^m := pow_le_pow_left₀ hz.le hu.le _
    _ ≤ (0.513:ℝ)^3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    _ ≤ _ := by norm_num

lemma cap_penalty {m : ℕ} {u : ℝ} (ha : Admissible m u) :
    0 ≤ (1-u)*rootZ m u^m ∧ (1-u)*rootZ m u^m ≤ rootZ m u^m := by
  have h := (pow_pos (critical_spec ha).1 m).le
  exact ⟨mul_nonneg (sub_nonneg.mpr ha.2.2) h,
    mul_le_of_le_one_left h (sub_le_self _ ha.2.1)⟩

theorem critical_mean_eq {m : ℕ} {u : ℝ} (ha : Admissible m u) :
    criticalMean m u (rootZ m u) = theta := by
  have h := critical_spec ha
  exact (balance_zero_iff h.2.1
    (((cap_penalty ha).2.trans (cap_power ha)).trans_lt (by norm_num))).mp h.2.2

lemma critical_shift {m : ℕ} {u : ℝ} (ha : Admissible m u) :
    let z := rootZ m u
    1/(1-z)-theta ≤ 2*(m:ℝ)*z^m ∧ z-q ≤ 2*(m:ℝ)*z^m := by
  let z := rootZ m u
  let a := (1-u)*z^m
  have hz : 0 < z := (critical_spec ha).1
  have hz' : z < 1 := (critical_spec ha).2.1
  have hq := q_pos
  have hq' := q_lt_one
  have ha' : a ≤ z^m := (cap_penalty ha).2
  have ha1 : a ≤ 1/2 := ha'.trans (cap_power ha)
  have hh : 0 < 1-a := by linarith
  have he : 1/(1-z) - theta = (m:ℝ)*a/(1-a) := by
    have h : 1/(1-z) - (m:ℝ)*(1-u)*z^m/(1-a) = theta := critical_mean_eq ha
    dsimp only [a] at h ⊢
    linarith
  have hu : 1/(1-z)-theta ≤ 2*(m:ℝ)*z^m := by
    rw [he,div_le_iff₀ hh]
    have h₁ := mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg m : 0 ≤ (m:ℝ))
    have h₂ := mul_le_mul_of_nonneg_left ha1 (show 0 ≤ (m:ℝ)*z^m by positivity)
    linarith
  refine ⟨hu,le_trans ?_ hu⟩
  change z-q ≤ 1/(1-z)-theta
  have hd : 0 < 1-z := by linarith
  have hp : 0 < 1-q := by linarith
  have hd' : (1-z)*(1-q) ≤ 1 :=
    (mul_le_of_le_one_right hd.le (by linarith)).trans (by linarith)
  rw [← q_formula]
  have e : 1/(1-z) - 1/(1-q) = (z-q)/((1-z)*(1-q)) := by field_simp <;> ring
  rw [e, le_div_iff₀ (mul_pos hd hp)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (critical_bounds ha).1) hd'

lemma geometric_difference {z : ℝ} (hz : q ≤ z) (m : ℕ) :
    z*(z^m-q^m) ≤ (m:ℝ)*z^m*(z-q) := by
  have hp := q_pos.trans_le hz
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ := mul_le_mul_of_nonneg_left ih hp.le
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ q_pos.le hz m)
      (mul_nonneg hp.le (sub_nonneg.mpr hz))
    rw [pow_succ z,pow_succ q,Nat.cast_succ]
    linarith

lemma critical_power_difference {m : ℕ} {u : ℝ} (ha : Admissible m u) :
    rootZ m u ^ m - q^m ≤ 6*(m:ℝ)^2*(rootZ m u ^ m)^2 := by
  let z := rootZ m u
  have hz : q ≤ z := (critical_bounds ha).1
  have hp : 0 < z := (critical_spec ha).1
  have h₁ := geometric_difference hz m
  have h₂ := mul_le_mul_of_nonneg_right (q_lower.le.trans hz)
    (sub_nonneg.mpr (pow_le_pow_left₀ q_pos.le hz m))
  have h₃ : z-q ≤ 2*(m:ℝ)*z^m := (critical_shift ha).2
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (m:ℝ)*z^m by positivity)
  change z^m - q^m ≤ 6*(m:ℝ)^2*(z^m)^2
  linarith

lemma critical_power_comparable :
    ∀ᶠ m : ℕ in atTop, ∀ u : ℝ, Admissible m u → rootZ m u ^ m ≤ 2*q^m := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num : (0:ℝ) ≤ 0.513) (by norm_num)
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1/12 by norm_num))] with m hm
  intro u ha
  have hz := (critical_spec ha).1
  have hu := (critical_bounds ha).2
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hu.le m)
    (sq_nonneg (m:ℝ))
  have h₁ : (m:ℝ)^2 * rootZ m u^m ≤ 1/12 := hp.trans hm.le
  linarith [critical_power_difference ha,
    mul_le_mul_of_nonneg_right h₁ (pow_pos hz m).le]

/-! ## Logarithmic profile and its quadratic remainder

The two tangent inequalities for log are a direct remainder bound
for the Taylor step in §19. All constants are uniform in u ∈ [0,1].
-/

def freeLog (z : ℝ) := Real.log z - Real.log (1-z) - theta*Real.log (2*z)

def criticalR (m : ℕ) (u : ℝ) : ℝ :=
  let z := rootZ m u
  Real.exp ((Real.log (partitionZ m u z) - theta*Real.log (2*z))/(1+theta))

def kappa (m : ℕ) (u : ℝ) : ℝ :=
  let z := rootZ m u
  -Real.log (2*z*partitionZ m u z)/(1+theta)

lemma criticalR_pos (m : ℕ) (u : ℝ) : 0 < criticalR m u := Real.exp_pos _

lemma criticalZ_pos {m : ℕ} {u : ℝ} (ha : Admissible m u) :
    0 < partitionZ m u (rootZ m u) := by
  obtain ⟨hz,hz',_⟩ := critical_spec ha
  exact mul_pos (div_pos hz (sub_pos.mpr hz'))
    (sub_pos.mpr (((cap_penalty ha).2.trans (cap_power ha)).trans_lt (by norm_num)))

theorem paper_eq_forty_seven {m : ℕ} {u : ℝ} (ha : Admissible m u) :
    let z := rootZ m u
    criticalR m u = (partitionZ m u z * ((2*z)^theta)⁻¹)^((1:ℝ)/(1+theta)) := by
  let z := rootZ m u
  have hp : 0 < partitionZ m u z := criticalZ_pos ha
  have hz : 0 < z := (critical_spec ha).1
  have h : 0 < partitionZ m u z * ((2*z)^theta)⁻¹ := by positivity
  change Real.exp ((Real.log (partitionZ m u z) - theta*Real.log (2*z))/(1+theta)) =
    (partitionZ m u z*((2*z)^theta)⁻¹)^((1:ℝ)/(1+theta))
  rw [Real.rpow_def_of_pos h,Real.log_mul hp.ne' (by positivity),
    Real.log_inv,Real.rpow_def_of_pos (show 0 < 2*z by positivity),Real.log_exp]
  congr 1
  ring

lemma R_free_log : Real.log R = freeLog q / (1+theta) := by
  have he : 1-q = p := by linarith [pq]
  rw [R, Real.log_exp, Real.log_div q_pos.ne' p_pos.ne',freeLog,he]

lemma log_profile {m : ℕ} {u : ℝ} (ha : Admissible m u) :
    let z := rootZ m u
    Real.log (criticalR m u/R) =
      (freeLog z - freeLog q + Real.log (1-(1-u)*z^m))/(1+theta) := by
  let z := rootZ m u
  have hz : 0 < z := (critical_spec ha).1
  have hz' : 0 < 1-z := sub_pos.mpr (critical_spec ha).2.1
  have hh : 0 < 1-(1-u)*z^m :=
    sub_pos.mpr (((cap_penalty ha).2.trans (cap_power ha)).trans_lt (by norm_num))
  have hlog : Real.log (criticalR m u) =
      (Real.log (partitionZ m u z) - theta*Real.log (2*z))/(1+theta) := Real.log_exp _
  change Real.log (criticalR m u/R) =
      (freeLog z - freeLog q + Real.log (1-(1-u)*z^m))/(1+theta)
  rw [Real.log_div (criticalR_pos m u).ne' R_pos.ne', hlog, R_free_log, partitionZ,
    Real.log_mul (div_pos hz hz').ne' hh.ne', Real.log_div hz.ne' hz'.ne',
    freeLog z]
  ring

lemma log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x-y)/y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  rw [sub_div,div_self hy.ne']
  exact h

lemma free_difference {z : ℝ} (hz : q ≤ z) (hu : z < 1) :
    0 ≤ freeLog z - freeLog q ∧
    freeLog z - freeLog q ≤ (z-q)/z * (1/(1-z)-theta) := by
  have hq := q_pos
  have hp := hq.trans_le hz
  have hq' := sub_pos.mpr q_lt_one
  have hz' := sub_pos.mpr hu
  have ht : 0 < theta-1 := by linarith [theta_bounds.1]
  have he : freeLog z - freeLog q = Real.log (1-q)-Real.log (1-z) -
      (theta-1)*(Real.log z - Real.log q) := by
    rw [freeLog,freeLog,Real.log_mul (by norm_num) hp.ne',Real.log_mul (by norm_num) hq.ne']
    ring
  rw [he]
  constructor
  · have h₁ := log_tangent hz' hq'
    have h₂ := mul_le_mul_of_nonneg_left (log_tangent hp hq) ht.le
    have heq : -((1-z-(1-q))/(1-q)) - (theta-1)*((z-q)/q) = 0 := by
      rw [← q_formula]
      field_simp <;> ring
    linarith
  · have h₁ := log_tangent hq' hz'
    have h₂ := mul_le_mul_of_nonneg_left (log_tangent hq hp) ht.le
    have heq : (1-q-(1-z))/(1-z) + (theta-1)*((q-z)/z) =
        (z-q)/z * (1/(1-z)-theta) := by field_simp <;> ring
    linarith

lemma profile_error {m : ℕ} {u : ℝ} (ha : Admissible m u) :
    let z := rootZ m u
    0 ≤ freeLog z - freeLog q ∧
    freeLog z - freeLog q ≤ 12*(m:ℝ)^2*(z^m)^2 := by
  let z := rootZ m u
  have hz : q ≤ z := (critical_bounds ha).1
  have hpos := q_pos.trans_le hz
  have hu : z < 1 := (critical_spec ha).2.1
  obtain ⟨hl,hhi⟩ := free_difference hz hu
  have h₀ : 0 ≤ 1/(1-z)-theta := by
    rw [← q_formula]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  have h₁ : 1/(1-z)-theta ≤ 2*(m:ℝ)*z^m := (critical_shift ha).1
  have h₂ : z-q ≤ 2*(m:ℝ)*z^m := (critical_shift ha).2
  have h₃ : (z-q)/z ≤ 6*(m:ℝ)*z^m := by
    apply (div_le_iff₀ hpos).mpr
    have h := mul_le_mul_of_nonneg_left (q_lower.le.trans hz)
      (show 0 ≤ (m:ℝ)*z^m by positivity)
    linarith
  refine ⟨hl, hhi.trans ?_⟩
  exact (mul_le_mul h₃ h₁ h₀ (by positivity)).trans_eq (by ring)

lemma log_loss {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    -x-2*x^2 ≤ Real.log (1-x) ∧ Real.log (1-x) ≤ -x := by
  have hp : 0 < 1-x := by linarith
  have h := log_tangent one_pos hp
  rw [Real.log_one] at h
  have h₁ : (1-(1-x))/(1-x) ≤ x+2*x^2 := by
    apply (div_le_iff₀ hp).mpr
    linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg x)]
  exact ⟨by linarith,by linarith [Real.log_le_sub_one_of_pos hp]⟩

/-- The explicit form of the Taylor estimate in the proof of Theorem 16. -/
theorem critical_log_expansion :
    ∀ᶠ m : ℕ in atTop, ∀ u : ℝ, Admissible m u →
      |Real.log (criticalR m u/R) + (1-u)*q^m/(1+theta)| ≤
        64*(m:ℝ)^2*(q^m)^2 := by
  filter_upwards [critical_power_comparable] with m hc
  intro u ha
  let z := rootZ m u
  let A := (1-u)*z^m
  let B₀ := (1-u)*q^m
  let V := (m:ℝ)^2*(z^m)^2
  have h₀ : 0 ≤ A := (cap_penalty ha).1
  have h₁ : A ≤ z^m := (cap_penalty ha).2
  have h₂ : z^m ≤ 1/2 := cap_power ha
  have h₃ : q^m ≤ z^m := pow_le_pow_left₀ q_pos.le (critical_bounds ha).1 m
  have h₄ : B₀ ≤ A := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr ha.2.2)
  have h₅ : A-B₀ ≤ 6*V := by
    have hh : z^m-q^m ≤ 6*(m:ℝ)^2*(z^m)^2 := critical_power_difference ha
    have h := mul_le_mul_of_nonneg_left h₃ ha.2.1
    dsimp only [A,B₀,V]
    linarith
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by have := ha.1; omega)
  have hv : A^2 ≤ V := (pow_le_pow_left₀ h₀ h₁ 2).trans
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hm))
  have hx : 0 ≤ V := (sq_nonneg _).trans hv
  have hh : V ≤ 4*(m:ℝ)^2*(q^m)^2 := by
    have hz : 0 ≤ z^m := h₀.trans h₁
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz (hc u ha) 2) (sq_nonneg (m:ℝ))
    dsimp only [V,z]
    linarith
  obtain ⟨hl,hu⟩ := log_loss h₀ (h₁.trans h₂)
  have hprof : 0 ≤ freeLog z - freeLog q ∧ freeLog z - freeLog q ≤ 12*V := by
    obtain ⟨hl',hu'⟩ := profile_error ha
    exact ⟨hl',by dsimp only [V,z];linarith⟩
  have he : |freeLog z-freeLog q+Real.log (1-A)+B₀| ≤ 12*V := by
    apply abs_le.mpr
    constructor <;> linarith [hprof.1,hprof.2]
  have hd : 1 ≤ 1+theta := by linarith [theta_pos]
  rw [log_profile ha,← add_div,abs_div,abs_of_pos (zero_lt_one.trans_le hd)]
  apply (div_le_iff₀ (zero_lt_one.trans_le hd)).mpr
  exact he.trans ((show 12*V ≤ 64*(m:ℝ)^2*(q^m)^2 by linarith).trans
    (le_mul_of_one_le_right (by positivity) hd))

end Hailstone
end
