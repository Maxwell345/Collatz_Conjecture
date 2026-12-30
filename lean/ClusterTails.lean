import Positive

/-!
# Concentration and the variance in Theorem 23, §20
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.
The input PgfEnvelope is the two-sided generating-function bound
immediately before the Markov argument.  It is deliberately separate
from WeightedTransfer, whose domain only extends to 1.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

def clusterVariance (m : ℕ) :=
  let r := q^m
  (r*(1-r) - (m:ℝ)^2*r^2/(theta*(theta-1)))/(1+theta)

def clusterDeviation (a X t m : ℕ) (ε : ℝ) :=
  (survivors a X t).filter fun x =>
    ε*intensity t m ≤ |(clusters m t x:ℝ)-intensity t m|

def PgfEnvelope (a X t m : ℕ) (A : ℝ) : Prop :=
  ∀ u : ℝ, 0.99 ≤ u → u ≤ 1.01 →
    weightedCount a X t m u ≤
      A*(survivors a X t).card*Real.exp ((u-1)*intensity t m)

lemma intensity_nonneg (t m : ℕ) : 0 ≤ intensity t m :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_pos q_pos _).le)
    (by linarith [theta_pos])

lemma log_plus {d : ℝ} (hd : 0 ≤ d) : d-d^2 ≤ Real.log (1+d) := by
  have hp : 0 < 1+d := by linarith
  have hh := log_tangent one_pos hp
  rw [Real.log_one] at hh
  have h : (1-(1+d))/(1+d) ≤ -(d-d^2) := by
    apply (div_le_iff₀ hp).mpr
    linarith [pow_nonneg hd 3]
  linarith

lemma log_minus {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 0.01) :
    -d-d^2 ≤ Real.log (1-d) := by
  have h := Real.abs_log_sub_add_sum_range_le
    (show |d| < 1 by rw [abs_of_nonneg hd];linarith) 2
  rw [abs_of_nonneg hd] at h
  have h₀ : d^3/(1-d) ≤ d^2/2 := by
    apply (div_le_iff₀ (by linarith : 0 < 1-d)).mpr
    linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg d),sq_nonneg d]
  norm_num [Finset.sum_range_succ] at h
  linarith [(abs_le.mp h).1]

def expTest (u L : ℝ) (j : ℕ) : ℝ :=
  u^j / Real.exp ((u-1)*L)

lemma expTest_eq {u : ℝ} (hu : 0 < u) (L : ℝ) (j : ℕ) :
    expTest u L j = Real.exp ((j:ℝ)*Real.log u-(u-1)*L) := by
  rw [expTest,Real.exp_sub,Real.exp_nat_mul,Real.exp_log hu]

lemma expTest_nonneg {u : ℝ} (hu : 0 < u) (L : ℝ) (j : ℕ) :
    0 ≤ expTest u L j := by rw [expTest_eq hu]; exact Real.exp_nonneg _

lemma markov_upper {ε L : ℝ} {j : ℕ} (he : 0 < ε) (heu : ε ≤ 1) (hL : 0 ≤ L)
    (h : ε*L ≤ (j:ℝ)-L) :
    Real.exp (ε^2*L/200) ≤ expTest (1+ε/100) L j := by
  let d := ε/100
  have hd : 0 < d := by unfold d; positivity
  have hu : d ≤ 0.01 := by unfold d; linarith
  have hpos : 0 ≤ d-d^2 := by nlinarith
  have hstep : (1+ε)*L ≤ (j:ℝ) := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hstep hpos
  have h₂ := mul_le_mul_of_nonneg_left (log_plus hd.le) (Nat.cast_nonneg j : 0 ≤ (j:ℝ))
  have h₃ := mul_le_mul_of_nonneg_right heu (mul_nonneg (sq_nonneg ε) hL)
  have h₄ := mul_nonneg (sq_nonneg ε) hL
  rw [expTest_eq (by positivity),Real.exp_le_exp]
  unfold d at h₁ h₂
  linarith

lemma markov_lower {ε L : ℝ} {j : ℕ} (he : 0 < ε) (heu : ε ≤ 1) (hL : 0 ≤ L)
    (h : ε*L ≤ -((j:ℝ)-L)) :
    Real.exp (ε^2*L/200) ≤ expTest (1-ε/100) L j := by
  let d := ε/100
  have hd : 0 < d := by unfold d; positivity
  have hu : d ≤ 0.01 := by unfold d; linarith
  have hneg : -d-d^2 ≤ 0 := by nlinarith
  have hstep : (j:ℝ) ≤ (1-ε)*L := by linarith
  have h₁ := mul_le_mul_of_nonpos_right hstep hneg
  have h₂ := mul_le_mul_of_nonneg_left (log_minus hd.le hu)
    (Nat.cast_nonneg j : 0 ≤ (j:ℝ))
  have h₃ := mul_nonneg (pow_nonneg he.le 3) hL
  have h₄ := mul_nonneg (sq_nonneg ε) hL
  rw [expTest_eq (by linarith : 0 < 1-ε/100),Real.exp_le_exp]
  unfold d at h₁ h₂
  linarith

lemma expTest_sum {a X t m : ℕ} {A u : ℝ} (h : PgfEnvelope a X t m A)
    (hl : 0.99 ≤ u) (hu : u ≤ 1.01) :
    (∑ x ∈ survivors a X t, expTest u (intensity t m) (clusters m t x)) ≤
      A*(survivors a X t).card := by
  unfold expTest
  rw [← Finset.sum_div,div_le_iff₀ (Real.exp_pos _)]
  exact h u hl hu

/-- Equation (64) from the generating-function envelope.
    The explicit constants are C = 2A and c = 1/200. -/
theorem chernoff_of_envelope {a X t m : ℕ} {ε A : ℝ}
    (he : 0 < ε) (heu : ε ≤ 1) (hA : 0 < A) (h : PgfEnvelope a X t m A) :
    ((clusterDeviation a X t m ε).card:ℝ)/(survivors a X t).card ≤
      2*A*Real.exp (-(ε^2*intensity t m/200)) := by
  let S := survivors a X t
  let E := clusterDeviation a X t m ε
  let L := intensity t m
  let U := 1+ε/100
  let V := 1-ε/100
  have hp : 0 < U := by unfold U; positivity
  have hn : 0 < V := by unfold V; linarith
  have hl := intensity_nonneg t m
  have h₁ := expTest_sum (u:=U) h (by unfold U;linarith) (by unfold U;linarith)
  have h₂ := expTest_sum (u:=V) h (by unfold V;linarith) (by unfold V;linarith)
  let F (x : ℕ) := expTest U L (clusters m t x) + expTest V L (clusters m t x)
  have hF (x : ℕ) : 0 ≤ F x :=
    add_nonneg (expTest_nonneg hp _ _) (expTest_nonneg hn _ _)
  have hsum : (E.card:ℝ)*Real.exp (ε^2*L/200) ≤ 2*A*S.card := by
    calc
      _ = ∑ _x ∈ E, Real.exp (ε^2*L/200) := by simp
      _ ≤ ∑ x ∈ E, F x := by
        refine Finset.sum_le_sum ?_
        intro x hx
        have hx' : ε*L ≤ |(clusters m t x:ℝ)-L| := (Finset.mem_filter.mp hx).2
        rcases le_total 0 ((clusters m t x:ℝ)-L) with hs|hs
        · rw [abs_of_nonneg hs] at hx'
          exact (markov_upper he heu hl hx').trans
            (le_add_of_nonneg_right (expTest_nonneg hn _ _))
        · rw [abs_of_nonpos hs] at hx'
          exact (markov_lower he heu hl hx').trans
            (le_add_of_nonneg_left (expTest_nonneg hp _ _))
      _ ≤ ∑ x ∈ S, F x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => hF x)
      _ ≤ _ := by
        unfold F L S
        rw [Finset.sum_add_distrib]
        linarith
  change (E.card:ℝ)/S.card ≤ 2*A*Real.exp (-(ε^2*L/200))
  by_cases hs : S.card = 0
  · rw [hs,Nat.cast_zero,div_zero];positivity
  have hs' : 0 < (S.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ hs' (Real.exp_pos _)]
  exact hsum

/-! ## A quantitative check on the variance formula -/

lemma q_lt_037 : q < 0.37 := by
  linarith [mul_le_mul_of_nonneg_left theta_fine.2.le p_pos.le,ptheta,pq]

lemma q_polynomial (m : ℕ) (hm : 2 ≤ m) : (m:ℝ)^2 * q^m ≤ 4*q^2 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    have hr : ((n:ℝ)+1)^2 * q ≤ (n:ℝ)^2 := by
      have h₁ := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)+1 by positivity)
        (show (n:ℝ)+1 ≤ 1.5*n by linarith) 2
      have h₂ := mul_le_mul_of_nonneg_left q_lt_037.le (sq_nonneg ((n:ℝ)+1))
      linarith [sq_nonneg (n:ℝ)]
    rw [Nat.cast_succ,pow_succ q]
    exact (le_of_eq (show ((n:ℝ)+1)^2*(q^n*q) = (((n:ℝ)+1)^2*q)*q^n by ring)).trans
      ((mul_le_mul_of_nonneg_right hr (pow_pos q_pos n).le).trans ih)

lemma variance_sandwich {m : ℕ} (hm : 2 ≤ m) :
    q^m/(4*(1+theta)) ≤ clusterVariance m ∧
      clusterVariance m ≤ q^m/(1+theta) := by
  have hθ : 0 < 1+theta := by linarith [theta_pos]
  have hden : 0.92 ≤ theta*(theta-1) := by
    linarith [mul_le_mul theta_fine.1.le (show 0.584 ≤ theta-1 by linarith [theta_fine.1])
      (by norm_num) theta_pos.le]
  have hd : 0 < theta*(theta-1) := by linarith
  have hq : 0 < q^m := pow_pos q_pos m
  have hq2 := pow_le_pow_left₀ q_pos.le q_lt_037.le 2
  have hr : q^m ≤ 0.14 := by
    linarith [pow_le_pow_of_le_one q_pos.le q_lt_one.le hm]
  have hc : (m:ℝ)^2*q^m/(theta*(theta-1)) ≤ 0.60 := by
    rw [div_le_iff₀ hd]
    linarith [q_polynomial m hm]
  have he : clusterVariance m =
      q^m*(1-q^m - (m:ℝ)^2*q^m/(theta*(theta-1)))/(1+theta) := by
    unfold clusterVariance
    ring
  rw [he,show q^m/(4*(1+theta)) = (q^m/4)/(1+theta) by ring]
  constructor
  · apply div_le_div_of_nonneg_right _ hθ.le
    linarith [mul_le_mul_of_nonneg_left hc hq.le,mul_le_mul_of_nonneg_left hr hq.le]
  · exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hq.le
      ((sub_le_self _ (by positivity)).trans (sub_le_self _ hq.le))) hθ.le

lemma variance_positive {m : ℕ} (hm : 2 ≤ m) : 0 < clusterVariance m := by
  have hθ := theta_pos
  exact (div_pos (pow_pos q_pos m) (by positivity)).trans_le (variance_sandwich hm).1

lemma variance_ratio :
    Tendsto (fun m : ℕ => clusterVariance m / q^m) atTop (𝓝 (1/(1+theta))) := by
  have h₁ := tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt_one
  have h₂ := tendsto_pow_const_mul_const_pow_of_lt_one 2 q_pos.le q_lt_one
  have h := (((tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub h₁).sub
    (h₂.div_const (theta*(theta-1)))).div_const (1+theta)
  rw [zero_div,sub_zero,sub_zero] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  have hq := q_pos
  have hp : 0 < theta*(theta-1) :=
    mul_pos theta_pos (by linarith [theta_bounds.1])
  have ht : 0 < 1+theta := by linarith [theta_pos]
  unfold clusterVariance
  field_simp <;> ring

/-- When the Poisson parameter diverges, the denominator in the
    standardized variable diverges too, even when m changes with X. -/
lemma growing_variance {t m : ℕ → ℕ} (hm : ∀ᶠ X in atTop, 2 ≤ m X)
    (hg : Tendsto (fun X => intensity (t X) (m X)) atTop atTop) :
    Tendsto (fun X => (t X:ℝ)*clusterVariance (m X)) atTop atTop := by
  have h0 := hg.atTop_mul_const (show (0:ℝ) < 1/4 by norm_num)
  refine tendsto_atTop_mono' atTop ?_ h0
  filter_upwards [hm] with X hX
  have hh := mul_le_mul_of_nonneg_left (variance_sandwich hX).1
    (Nat.cast_nonneg (t X) : 0 ≤ (t X:ℝ))
  unfold intensity
  refine le_trans ?_ hh
  exact le_of_eq (by ring)

/-- The third-order Taylor remainder after the scaling of §20. -/
lemma scaled_cubic (b : ℝ) {t m : ℕ → ℕ} (hm : ∀ᶠ X in atTop, 2 ≤ m X)
    (hg : Tendsto (fun X => intensity (t X) (m X)) atTop atTop) :
    Tendsto (fun X => (t X:ℝ)*q^(m X) *
      |b/Real.sqrt ((t X:ℝ)*clusterVariance (m X))|^3) atTop (𝓝 0) := by
  have hv := growing_variance hm hg
  have hs : Tendsto (fun X => Real.sqrt ((t X:ℝ)*clusterVariance (m X))) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro c
    filter_upwards [hv.eventually (eventually_ge_atTop (c^2))] with X hX
    exact Real.le_sqrt_of_sq_le hX
  have hu := (tendsto_const_nhds (x:=4*(1+theta)*|b|^3) (f:=atTop)).div_atTop hs
  refine squeeze_zero' ?_ ?_ hu
  · exact Eventually.of_forall fun X => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_pos q_pos _).le) (pow_nonneg (abs_nonneg _) 3)
  · filter_upwards [hm,hv.eventually_gt_atTop 0] with X hX hpos
    let v := (t X:ℝ)*clusterVariance (m X)
    have h₀ : 0 < v := hpos
    have h₁ := Real.sqrt_pos.mpr h₀
    have hθ : 0 < 4*(1+theta) := by linarith [theta_pos]
    have hq := (div_le_iff₀ hθ).mp (variance_sandwich hX).1
    have h₂ : (t X:ℝ)*q^(m X) ≤ v*(4*(1+theta)) := by
      unfold v
      linarith [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (t X) : 0 ≤ (t X:ℝ))]
    change (t X:ℝ)*q^(m X) * |b/Real.sqrt v|^3 ≤ 4*(1+theta)*|b|^3/Real.sqrt v
    refine (mul_le_mul_of_nonneg_right h₂ (pow_nonneg (abs_nonneg _) 3)).trans ?_
    apply le_of_eq
    rw [abs_div,abs_of_pos h₁]
    rw [div_pow, pow_succ (Real.sqrt v) 2, Real.sq_sqrt h₀.le]
    field_simp <;> ring

end Hailstone
end
