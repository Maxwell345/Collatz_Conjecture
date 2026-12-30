import Direct

/-!
# Using (56) instead of the long-time transfer at t = L
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.

The normalizer at u = 1 is bounded from below by (3). Thus the
reference ratio (53) alone suffices at L, as suggested by §16.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

def refScaled (m t : ℕ) (u : ℝ) := positiveRef m t u / criticalR m u^t
def obsScaled (a X t m : ℕ) (u : ℝ) :=
  weightedCount a X t m u / ((X:ℝ)*criticalR m u^t)
def directLoss (X t : ℕ) := 336*(1+(t:ℝ))*two (aStar*t)/(X:ℝ)

lemma scaled_difference {a X t m : ℕ} {u : ℝ} (ha : 0 < a) (hX : 0 < X)
    (ht : 0 < t) (had : Admissible m u) :
    |obsScaled a X t m u - refScaled m t u| ≤ directLoss X t := by
  have hp : 0 < (X:ℝ) := by exact_mod_cast hX
  have hr := criticalR_pos m u
  have he : obsScaled a X t m u - refScaled m t u =
      (weightedCount a X t m u - X*positiveRef m t u) / ((X:ℝ)*criticalR m u^t) := by
    unfold obsScaled refScaled
    field_simp <;> ring
  rw [he,abs_div,abs_of_pos (mul_pos hp (pow_pos hr t)),
    div_le_iff₀ (mul_pos hp (pow_pos hr t))]
  exact (paper_eq_fifty_six ha ht had.1 had.2.1 had.2.2 X).trans_eq
    (by unfold directLoss;field_simp <;> ring)

lemma directLoss_nonneg (X t : ℕ) : 0 ≤ directLoss X t :=
  div_nonneg (mul_nonneg (by positivity) (two_pos _).le) (Nat.cast_nonneg _)

lemma aStar_upper : aStar ≤ 2/3 :=
  (div_le_iff₀ (show 0 < 1+theta by linarith [theta_pos])).mpr
    (by linarith [theta_bounds.2])

lemma directLoss_tends_zero :
    Tendsto (fun X => directLoss X (horizon X)*(horizon X:ℝ)^2) atTop (𝓝 0) := by
  have hu : two (-(1/3:ℝ)) < 1 := by rw [← two_zero]; exact two_lt (by norm_num)
  have h := ((tendsto_pow_const_mul_const_pow_of_lt_one 3 (two_pos _).le hu).comp
    horizon_atTop).const_mul 1344
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun X => mul_nonneg
    (directLoss_nonneg X _) (sq_nonneg _)) ?_ h
  filter_upwards [eventually_large 1] with X hX
  let t := horizon X
  have ht : 1 ≤ (t:ℝ) := by exact_mod_cast hX
  have hx := horizon_bounds (X:=X) (t:=t) hX rfl
  have hp : 0 < (X:ℝ) := by exact_mod_cast hx.2.2
  have h₂ : two (t:ℝ) ≤ 2*X := by rw [two_nat];exact_mod_cast hx.2.1
  have hg : two (aStar*t) ≤ (two (-(1/3:ℝ)))^t * (2*X) := by
    calc
      _ ≤ two ((t:ℝ)*(-(1/3:ℝ)) + (t:ℝ)) := two_mono
        (by linarith [mul_le_mul_of_nonneg_right aStar_upper
          (Nat.cast_nonneg t : 0 ≤ (t:ℝ))])
      _ = (two (-(1/3:ℝ)))^t * two (t:ℝ) := by rw [two_add,two_mul_nat]
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (pow_pos (two_pos _) _).le
  have h₀ : 1+(t:ℝ) ≤ 2*t := by linarith
  have hf : directLoss X t ≤ 1344*(t:ℝ)*(two (-(1/3:ℝ)))^t := by
    rw [directLoss,div_le_iff₀ hp]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h₀ (show (0:ℝ) ≤ 336 by norm_num)) hg
      (two_pos _).le (by positivity)).trans_eq (by ring)
  change directLoss X t*(t:ℝ)^2 ≤ 1344*((t:ℝ)^3*(two (-(1/3:ℝ)))^t)
  exact (mul_le_mul_of_nonneg_right hf (sq_nonneg _)).trans_eq (by ring)

lemma reference_free_lower :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 3 ≤ m →
      A ≤ refScaled m (horizon X) 1*(horizon X:ℝ)^2 := by
  obtain ⟨A,hA,hden⟩ := denominator
  refine ⟨A/2,by positivity,?_⟩
  filter_upwards [eventually_ten,eventually_ge_atTop 1,
    directLoss_tends_zero.eventually (gt_mem_nhds (show (0:ℝ) < A/2 by positivity))]
    with X ht hX he
  intro m hm
  let t := horizon X
  have ht₀ : 0 < t := by change 10 ≤ t at ht;omega
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have hp : 0 < (X:ℝ) := by exact_mod_cast hX
  have hr := R_pos
  have hh : Real.sqrt (t:ℝ) ≤ t :=
    (Real.sqrt_le_left (Nat.cast_nonneg _)).mpr (by nlinarith)
  have hl : A ≤ obsScaled 1 X t m 1*(t:ℝ)^2 := by
    rw [obsScaled,weighted_one,criticalR_one hm,div_mul_eq_mul_div,
      le_div_iff₀ (mul_pos hp (pow_pos hr t))]
    have h₁ := mul_le_mul_of_nonneg_left hh
      (show 0 ≤ ((survivors 1 X t).card:ℝ)*t by positivity)
    linarith [hden 1 X t ht rfl]
  have hb := (abs_le.mp (scaled_difference (a:=1) (t:=t) one_pos hX ht₀
    (m:=m) (u:=1) ⟨hm,zero_le_one,le_rfl⟩)).2
  have hhi := mul_le_mul_of_nonneg_right hb (sq_nonneg (t:ℝ))
  change directLoss X t*(t:ℝ)^2 < A/2 at he
  change A/2 ≤ refScaled m t 1*(t:ℝ)^2
  linarith

lemma scaled_ref_ratio {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (h53 : ReferenceRatio horizon m) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Tendsto (fun X => refScaled (m X) (horizon X) u /
      refScaled (m X) (horizon X) 1) atTop (𝓝 1) := by
  refine (h53 u hu hu').congr' ?_
  filter_upwards [hm.eventually (eventually_ge_atTop 3)] with X hX
  unfold refScaled
  rw [criticalR_one hX,div_pow]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- Short-window transfer, with (53) as its only analytic input. -/
theorem weighted_at_L {a m : ℕ → ℕ} (ha : ∀ X, 0 < a X)
    (hm : Tendsto m atTop atTop) (h53 : ReferenceRatio horizon m) :
    WeightedTransfer a horizon m := by
  intro u hu hu'
  obtain ⟨A,hA,hfree⟩ := reference_free_lower
  have hcmp := scaled_ref_ratio hm h53 hu hu'
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hfree,hcmp.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    directLoss_tends_zero.eventually (gt_mem_nhds (show (0:ℝ) < δ*(A/2) by positivity)),
    hm.eventually (eventually_ge_atTop 3),eventually_ten,eventually_ge_atTop 1]
    with X hf hc hsmall hmX ht hX
  let t := horizon X
  let D := refScaled (m X) t 1
  let N := refScaled (m X) t u
  have ht₀ : 0 < t := by change 10 ≤ t at ht;omega
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht₀
  have hd : A ≤ D*(t:ℝ)^2 := hf (m X) hmX
  have hD : 0 < D := by
    by_contra! hh
    exact not_lt_of_ge (hd.trans (mul_nonpos_of_nonpos_of_nonneg hh (sq_nonneg _))) hA
  have h₁ : 1/2*D < N := (lt_div_iff₀ hD).mp hc
  have hN : 0 < N := lt_trans (by positivity) h₁
  have h₂ : A/2 ≤ N*(t:ℝ)^2 := by
    linarith [mul_le_mul_of_nonneg_right h₁.le (sq_nonneg (t:ℝ))]
  have hs := scaled_difference (m:=m X) (u:=u) (ha X) hX ht₀ ⟨hmX,hu,hu'⟩
  have hb : directLoss X t < δ*N := by
    refine lt_of_mul_lt_mul_right ?_ (sq_nonneg (t:ℝ))
    change directLoss X t*(t:ℝ)^2 < δ*(A/2) at hsmall
    linarith [mul_le_mul_of_nonneg_left h₂ hδ.le]
  have he : weightedCount (a X) X t (m X) u / ((X:ℝ)*positiveRef (m X) t u) =
      obsScaled (a X) X t (m X) u / N := by
    have hr := criticalR_pos (m X) u
    unfold N obsScaled refScaled
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    have hn := (pow_pos hr t).ne'
    field_simp <;> ring
  change dist (weightedCount (a X) X t (m X) u / ((X:ℝ)*positiveRef (m X) t u)) 1 < δ
  rw [Real.dist_eq,he,div_sub_one hN.ne',abs_div,abs_of_pos hN,div_lt_iff₀ hN]
  exact hs.trans_lt hb

/-- Theorem 16 at t=L under (53), bypassing the full theorem (62). -/
theorem poisson_at_L_of_reference {a m : ℕ → ℕ} {L : ℝ} (ha : ∀ X, 0 < a X)
    (hL : 0 ≤ L)
    (hi : Tendsto (fun X => intensity (horizon X) (m X)) atTop (𝓝 L))
    (h53 : ReferenceRatio horizon m) (n : ℕ) :
    Tendsto (fun X => atom (survivors (a X) X (horizon X)) (clusters (m X) (horizon X)) n)
      atTop (𝓝 (poissonAtom L n)) :=
  poisson_of_inputs hL horizon_atTop hi h53
    (weighted_at_L ha (cap_to_infinity horizon_atTop hi) h53) n

end Hailstone
end
