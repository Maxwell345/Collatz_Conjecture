import Concentration

/-!
# Ordinary growth, Theorem 2(a) and the time-L part of 2(b)
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

def ordinaryOnes (j x : ℕ) := ∑ i ∈ Finset.range j, if bit (C^[i] x) then 1 else (0:ℕ)
def gain (j x : ℕ) := (1+theta)*(ordinaryOnes j x : ℝ) - j
def slope (x : ℕ) : ℝ := if bit x then 3 else 1/2

@[simp] lemma ordinary_zero (x : ℕ) : ordinaryOnes 0 x = 0 := by simp [ordinaryOnes]

lemma ordinary_add (n m x : ℕ) :
    ordinaryOnes (n+m) x = ordinaryOnes n x + ordinaryOnes m (C^[n] x) := by
  unfold ordinaryOnes
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Nat.add_comm n j, Function.iterate_add_apply]

lemma ordinary_succ (n x : ℕ) :
    ordinaryOnes (n+1) x = ordinaryOnes n (C x) + if bit x then 1 else 0 := by
  unfold ordinaryOnes
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]

lemma ordinary_tick (x : ℕ) :
    ordinaryOnes (ticks (bit x)) x = if bit x then 1 else 0 := by
  cases h : bit x with
  | false => simp [ticks,ordinaryOnes,h]
  | true =>
    change ordinaryOnes 2 x = 1
    rw [ordinary_succ 1,ordinary_succ 0,ordinary_zero, h, odd_C_even h] <;> rfl

lemma ordinary_bits (j x : ℕ) :
    ordinaryOnes (cost (bits j x)) x = ones (bits j x) := by
  induction j generalizing x with
  | zero => simp [bits]
  | succ j ih =>
    rw [bits,cost_cons,Nat.add_comm (cost _),ordinary_add,clocks,ordinary_tick,ih]
    cases hb : bit x <;> simp [Nat.add_comm]

lemma ordinary_packet {h m t x : ℕ} {v : Tiles} (hz : (h,v) ∈ packets m t)
    (hr : Reads (packetWord (h,v)) x) :
    ordinaryOnes (h+duration v) x = v.length := by
  let w := leadingZeros h ++ tileWord v
  have he : bits (w.length+1) x = w++[true] := by
    change bits (w++[true]).length x = w++[true] at hr
    simpa only [List.length_append,List.length_singleton] using hr
  have hp := (right_end he).1
  have hn := ordinary_bits w.length x
  rw [hp] at hn
  obtain ⟨hl,ho,_⟩ := path_stats (mem_packets.mp hz).2
  have hc : cost w = h+duration v := by
    simp only [w,cost,duration,List.length_append,ones_append,leading_length,leading_ones,
      hl,ho]
    omega
  have hw : ones w = v.length := by simp [w,ho]
  rw [hc,hw] at hn
  exact hn

lemma ordinary_monotone {i j : ℕ} (h : i ≤ j) (x : ℕ) :
    ordinaryOnes i x ≤ ordinaryOnes j x ∧ ordinaryOnes j x ≤ ordinaryOnes i x + (j-i) := by
  have hs : ordinaryOnes (j-i) (C^[i] x) ≤ j-i := by
    calc
      _ ≤ ∑ _a ∈ Finset.range (j-i), (1:ℕ) := by
        unfold ordinaryOnes
        refine Finset.sum_le_sum ?_
        intro a _
        split <;> omega
      _ = _ := by simp
  have he : ordinaryOnes j x = ordinaryOnes i x + ordinaryOnes (j-i) (C^[i] x) := by
    rw [← ordinary_add, Nat.add_sub_of_le h]
  omega

lemma ordinary_separation (j x : ℕ) : 2 * ordinaryOnes j x ≤ j+1 := by
  induction j using Nat.strong_induction_on generalizing x with
  | h j ih =>
    cases j with
    | zero => simp
    | succ n =>
      rw [ordinary_succ]
      cases h : bit x with
      | false =>
        have h₁ := ih n (by omega) (C x)
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      | true =>
        cases n with
        | zero => simp
        | succ n =>
          have h₁ := ih n (by omega) (C (C x))
          rw [ordinary_succ, odd_C_even h]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega

lemma two_theta : two theta = 3 := by
  rw [two,theta_log, Real.exp_log (by norm_num)]

lemma gain_succ (n x : ℕ) : two (gain (n+1) x) = slope x * two (gain n (C x)) := by
  have h : gain (n+1) x = (if bit x then theta else -1) + gain n (C x) := by
    unfold gain
    rw [ordinary_succ]
    cases hb : bit x <;> simp <;> ring
  rw [h,two_add]
  cases hb : bit x with
  | false => simp [slope,hb,two_neg,one_div]
  | true => simp [slope,hb,two_theta]

lemma affine_ordinary (x : ℕ) :
    (x:ℝ)*slope x ≤ C x ∧ (C x:ℝ) ≤ (x:ℝ)*slope x + 1 := by
  cases hb : bit x with
  | false =>
    have he : 2 * C x = x := by rw [(when_zero hb).2.2,(when_zero hb).2.1]
    have he' : 2*(C x:ℝ) = x := by exact_mod_cast he
    simp only [slope,hb,Bool.false_eq_true,↓reduceIte]
    constructor <;> linarith
  | true =>
    rw [(when_one hb).2.2]
    simp only [slope,hb,↓reduceIte]
    push_cast
    constructor <;> linarith

lemma suffix_bound {t j : ℕ} (hj : j ≤ 2*t) (x : ℕ) :
    two (gain j x) ≤ two (0.585*(t:ℝ)+2) := by
  have hn : 2*(ordinaryOnes j x:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast ordinary_separation j x
  have ht : (j:ℝ) ≤ 2*(t:ℝ) := by exact_mod_cast hj
  apply two_mono
  unfold gain
  linarith [mul_le_mul_of_nonneg_right theta_fine.2.le
    (Nat.cast_nonneg (ordinaryOnes j x) : 0 ≤ (ordinaryOnes j x:ℝ))]

/-- Equation (19) with an explicit error j · 2^(0.585 t + 2). -/
theorem paper_eq_nineteen {t j : ℕ} (hj : j ≤ 2*t) (x : ℕ) :
    (x:ℝ)*two (gain j x) ≤ C^[j] x ∧
    ((C^[j] x:ℕ):ℝ) ≤ (x:ℝ)*two (gain j x) + (j:ℝ)*two (0.585*(t:ℝ)+2) := by
  induction j generalizing x with
  | zero => simp [gain]
  | succ j ih =>
    obtain ⟨hl,hu⟩ := ih (by omega) (C x)
    obtain ⟨h₀,h₁⟩ := affine_ordinary x
    have hp := (two_pos (gain j (C x))).le
    have hs := suffix_bound (t:=t) (j:=j) (by omega) (C x)
    rw [Function.iterate_succ_apply, gain_succ, Nat.cast_succ]
    constructor <;> linarith [mul_le_mul_of_nonneg_right h₀ hp, mul_le_mul_of_nonneg_right h₁ hp]

/-! ## Transfer the two signs to the ordinary clock -/

lemma K_up {t K : ℕ}
    (h : |(K:ℝ)-(t:ℝ)/(1+meanGap 2)| ≤ 3*zeta*t) :
    0.423*(t:ℝ) ≤ K := by
  have hd : 0 < 1+meanGap 2 := by linarith [mean_two.1]
  have h₀ : 0.42301*(t:ℝ) ≤ (t:ℝ)/(1+meanGap 2) := by
    apply (le_div_iff₀ hd).mpr
    have hu := mul_le_mul_of_nonneg_left mean_two.2.le
      (Nat.cast_nonneg t : 0 ≤ (t:ℝ))
    linarith [(Nat.cast_nonneg t : 0 ≤ (t:ℝ))]
  have h₁ := (abs_le.mp h).1
  unfold zeta at h₁
  linarith [(Nat.cast_nonneg t : 0 ≤ (t:ℝ))]

lemma K_down {t K m : ℕ} (hm : 3 ≤ m)
    (h : |(K:ℝ)-(t:ℝ)/(1+meanGap m)| ≤ 3*zeta*t) :
    0.333*(t:ℝ) ≤ K ∧ (K:ℝ) ≤ 0.385*t := by
  have hl : 1.599 ≤ meanGap m :=
    mean_three.1.le.trans (mean_mono (by decide) hm)
  have hu := (mean_range (m:=m) (by omega)).2
  have hd : 0 < 1+meanGap m := by linarith
  have ht : (0:ℝ) ≤ t := Nat.cast_nonneg _
  have h₀ : (t:ℝ)/3 ≤ (t:ℝ)/(1+meanGap m) := by
    apply (le_div_iff₀ hd).mpr
    linarith [mul_le_mul_of_nonneg_left hu ht]
  have h₁ : (t:ℝ)/(1+meanGap m) ≤ 0.38499*(t:ℝ) := by
    apply (div_le_iff₀ hd).mpr
    linarith [mul_le_mul_of_nonneg_left hl ht]
  obtain ⟨h₂,h₃⟩ := abs_le.mp h
  unfold zeta at h₂ h₃
  constructor <;> linarith

theorem paper_eq_twenty {m t h x : ℕ} {v : Tiles} (hm : Narrow m t) (hm' : 3 ≤ m)
    (hz : (h,v) ∈ packets m t) (hr : Reads (packetWord (h,v)) x)
    (hc : |(v.length:ℝ) - (t:ℝ)/(1+meanGap m)| ≤ 3*zeta*t) :
    0.333*(t:ℝ) ≤ v.length ∧ (v.length:ℝ) ≤ 0.385*t ∧
      gain (h+duration v) x ≤ -0.004775*(t:ℝ)+1 := by
  obtain ⟨hl,hu⟩ := K_down hm' hc
  refine ⟨hl,hu,?_⟩
  have hτ := (packet_cylinder_size hz hm.lt).2.1
  have hh : (t:ℝ) ≤ ((h+duration v:ℕ):ℝ)+1 := by
    exact_mod_cast (show t ≤ h+duration v+1 by omega)
  rw [gain,ordinary_packet hz hr]
  linarith [mul_le_mul_of_nonneg_right theta_fine.2.le
    (Nat.cast_nonneg v.length : 0 ≤ (v.length:ℝ))]

lemma typical_up {x X t : ℕ} (ht : 1000 ≤ t) (htX : t = horizon X)
    (hm : Narrow 2 t) (hx : Typical 2 X t x) :
    (x:ℝ)*(X:ℝ)^(0.09:ℝ) ≤ C^[t] x := by
  obtain ⟨_,h,v,hz,hr,_,hc⟩ := hx
  have hup := K_up hc
  have hτ := (packet_cylinder_size hz hm.lt).2.2
  have hk := ordinary_packet hz hr
  have hn : v.length ≤ ordinaryOnes t x + 1 := by
    rcases le_total (h+duration v) t with he|he
    · have := (ordinary_monotone he x).1
      omega
    · have := (ordinary_monotone he x).2
      omega
  have hn' : (v.length:ℝ) ≤ (ordinaryOnes t x:ℝ) + 1 := by exact_mod_cast hn
  have ht' : 1000 ≤ (t:ℝ) := by exact_mod_cast ht
  have hg : 0.09*(t:ℝ) ≤ gain t x := by
    unfold gain
    linarith [mul_le_mul_of_nonneg_right theta_fine.1.le
      (Nat.cast_nonneg (ordinaryOnes t x) : 0 ≤ (ordinaryOnes t x:ℝ))]
  have hpow := X_pow_upper (t:=t) (by omega) htX (show (0:ℝ) ≤ 0.09 by norm_num)
  exact (mul_le_mul_of_nonneg_left (hpow.trans (two_mono hg)) (Nat.cast_nonneg x)).trans
    (paper_eq_nineteen (t:=t) (j:=t) (by omega) x).1

lemma typical_gain_down {x X t m : ℕ} (ht : 10000 ≤ t) (hm : Narrow m t)
    (hm' : 3 ≤ m) (hx : Typical m X t x) : gain t x ≤ -0.004*(t:ℝ)-1 := by
  obtain ⟨_,h,v,hz,hr,_,hc⟩ := hx
  have hu := (K_down hm' hc).2
  have hτ := (packet_cylinder_size hz hm.lt).2.1
  have hk := ordinary_packet hz hr
  have hn : ordinaryOnes t x ≤ v.length + 1 := by
    rcases le_total (h+duration v) t with he|he
    · have := (ordinary_monotone he x).2
      omega
    · have := (ordinary_monotone he x).1
      omega
  have hn' : (ordinaryOnes t x:ℝ) ≤ (v.length:ℝ) + 1 := by exact_mod_cast hn
  have ht' : 10000 ≤ (t:ℝ) := by exact_mod_cast ht
  unfold gain
  linarith [mul_le_mul_of_nonneg_right theta_fine.2.le
    (Nat.cast_nonneg (ordinaryOnes t x) : 0 ≤ (ordinaryOnes t x:ℝ))]

lemma large_start {x X t : ℕ} (ht : 0 < t) (htX : t = horizon X)
    (hx : (X:ℝ)^(0.8:ℝ) ≤ x) : two (0.8*((t:ℝ)-1)) ≤ x := by
  have hp := horizon_bounds ht htX
  have hl : (2:ℝ)^t ≤ 2*X := by exact_mod_cast hp.2.1
  have hX : 0 < (X:ℝ) := by exact_mod_cast hp.2.2
  have hlog := Real.log_le_log (by positivity) hl
  rw [Real.log_pow, Real.log_mul (by norm_num) hX.ne'] at hlog
  refine le_trans ?_ hx
  rw [two, Real.rpow_def_of_pos hX, Real.exp_le_exp]
  linarith

/-- Conditioning only up to t, this deterministic estimate applies at
    any j ≤ 2t once the linear gain is at most -t/250 - 1. -/
lemma drop_from_gain {x X t j : ℕ} (ht : 10000 ≤ t) (htX : t = horizon X)
    (hj : j ≤ 2*t) (hx : (X:ℝ)^(0.8:ℝ) ≤ x)
    (habs : (t:ℝ)+1 ≤ two (0.1*t)) (hg : gain j x ≤ -0.004*(t:ℝ)-1) :
    ((C^[j] x:ℕ):ℝ) ≤ (x:ℝ)*(X:ℝ)^(-(1/250:ℝ)) := by
  have ht0 : 0 < t := by omega
  have ht' : 10000 ≤ (t:ℝ) := by exact_mod_cast ht
  have hj' : (j:ℝ) ≤ 2*(t:ℝ) := by exact_mod_cast hj
  have hjb : (j:ℝ) ≤ two (1+0.1*(t:ℝ)) := by rw [two_add,two_one]; linarith
  have hlarge := large_start ht0 htX hx
  have herr : (j:ℝ)*two (0.585*t+2) ≤ (x:ℝ)*two (-0.004*t-1) := by
    calc
      _ ≤ two (1+0.1*(t:ℝ))*two (0.585*t+2) :=
        mul_le_mul_of_nonneg_right hjb (two_pos _).le
      _ ≤ two (0.8*((t:ℝ)-1))*two (-0.004*t-1) := by
        rw [← two_add,← two_add]
        exact two_mono (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right hlarge (two_pos _).le
  have hpow := two_to_X ht0 htX (show (0:ℝ) < 1/250 by norm_num)
  have he : two (-0.004*(t:ℝ)-1) = two (-(1/250:ℝ)*t)/2 := by
    rw [two_sub,two_one, show (0.004:ℝ) = 1/250 by norm_num]
  have hlin := mul_le_mul_of_nonneg_left (two_mono hg) (Nat.cast_nonneg x)
  have hfinal := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg x)
  rw [he] at herr hlin
  linarith [(paper_eq_nineteen hj x).2]

/-! ## The actual exceptional fractions -/

def upExceptions (a X : ℕ) : Finset ℕ :=
  (waitingSet a X (horizon X) 3).filter fun x =>
    ((C^[horizon X] x:ℕ):ℝ) < (x:ℝ)*(X:ℝ)^(0.09:ℝ)

def downExceptions (a X k : ℕ) : Finset ℕ :=
  (waitingSet a X (horizon X) k).filter fun x =>
    (x:ℝ)*(X:ℝ)^(-(1/250:ℝ)) < ((C^[horizon X] x:ℕ):ℝ)

lemma eventually_large (n : ℕ) : ∀ᶠ X : ℕ in atTop, n ≤ horizon X :=
  horizon_atTop.eventually (eventually_ge_atTop n)

lemma waiting_positive {a X m : ℕ} (hX : 0 < X)
    (hb : baseSize X (horizon X) m/8 ≤ (B a X (horizon X) (m+1):ℝ)) :
    0 < B a X (horizon X) (m+1) := by
  have hp : 0 < baseSize X (horizon X) m := base_pos hX
  exact_mod_cast (show 0 < (B a X (horizon X) (m+1):ℝ) by linarith)

/-- Theorem 2(a), equation (6). Uniform in a. The exponent is fixed,
    strictly positive, and has no dependence on the interval. -/
theorem paper_eq_six :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop, ∀ a : ℕ, 0 < a →
      0 < B a X (horizon X) 3 ∧
      ((upExceptions a X).card:ℝ) / B a X (horizon X) 3 ≤
        144*(X:ℝ)^(-η) := by
  refine ⟨earlyExponent,earlyExponent_pos,?_⟩
  filter_upwards [paper_lemma_four, eventually_large 2000000,eventually_ge_atTop 1]
    with X he ht hX
  intro a _
  have hm : Narrow 2 (horizon X) := ⟨le_rfl,by omega⟩
  obtain ⟨hl,_,hb⟩ := he a 2 hm
  have hp : 0 < B a X (horizon X) 3 :=
    waiting_positive (a:=a) (m:=2) hX hl
  have hsub : upExceptions a X ⊆ atypical a X (horizon X) 2 := by
    intro x hx
    obtain ⟨hw,he'⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hw, fun h =>
      (not_lt_of_ge (typical_up (by omega) rfl hm h)) he'⟩
  refine ⟨hp,(div_le_iff₀ (by exact_mod_cast hp)).mpr ?_⟩
  exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hb

lemma narrow_down :
    ∀ᶠ X : ℕ in atTop, ∀ a m : ℕ, 3 ≤ m → Narrow m (horizon X) →
      0 < B a X (horizon X) (m+1) ∧
      ((downExceptions a X (m+1)).card:ℝ) ≤
        144*(X:ℝ)^(-earlyExponent) * B a X (horizon X) (m+1) := by
  filter_upwards [paper_lemma_four, eventually_large 10000, eventually_ge_atTop 1,
    horizon_atTop.eventually (absorb_linear (show (0:ℝ) < 0.1 by norm_num))]
    with X he ht hX ha
  intro a m hm' hm
  obtain ⟨hl,_,hb⟩ := he a m hm
  have hsub : downExceptions a X (m+1) ⊆ atypical a X (horizon X) m := by
    intro x hx
    obtain ⟨hw,hx⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hw,?_⟩
    intro h
    have hg := typical_gain_down ht hm hm' h
    exact (not_lt_of_ge (drop_from_gain (X:=X) ht rfl (by omega) h.1 ha hg)) hx
  exact ⟨waiting_positive hX hl, le_trans (by exact_mod_cast Finset.card_le_card hsub) hb⟩

/-! ## Truncation at m₀ = ⌊ζ L⌋ in the last paragraph of §4 -/

lemma renewal_union_bound (m t : ℕ) : 1-(t:ℝ)*fair m ≤ renewal m t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t = 0
    · simp [ht]
    let A := 1 - ((t:ℝ)-1)*fair m
    have ha (i : ℕ) : A ≤ renewal m (t-(i+2)) := by
      have hi : ((t-(i+2):ℕ):ℝ)+1 ≤ (t:ℝ) := by
        exact_mod_cast (show t-(i+2)+1 ≤ t by omega)
      have hc := mul_le_mul_of_nonneg_right hi (fair_pos m).le
      unfold A
      linarith [ih (t-(i+2)) (by omega)]
    rw [paper_eq_ten m (Nat.pos_of_ne_zero ht)]
    calc
      _ ≤ (1 - fair m) * A := by
        have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
        have hp := mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg (fair m))
        unfold A
        linarith
      _ = ∑ i ∈ Finset.range m, fair (i+1)*A := by rw [← Finset.sum_mul,fair_sum]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (fair_pos _).le

lemma initial_union_bound (m t : ℕ) :
    1-((t:ℝ)+1)*fair m ≤ waitingMass m t := by
  calc
    _ ≤ (1-fair (m+1))*(1-(t:ℝ)*fair m) := by
      rw [fair_succ]
      linarith [fair_pos m, mul_nonneg (Nat.cast_nonneg t : 0 ≤ (t:ℝ)) (sq_nonneg (fair m))]
    _ = ∑ h ∈ Finset.range (m+1), fair (h+1)*(1-(t:ℝ)*fair m) := by
      rw [← Finset.sum_mul,fair_sum]
    _ ≤ _ := by
      unfold waitingMass
      refine Finset.sum_le_sum ?_
      intro h _
      have ht : ((t-(h+1):ℕ):ℝ) ≤ t := by exact_mod_cast Nat.sub_le t (h+1)
      refine mul_le_mul_of_nonneg_left ?_ (fair_pos _).le
      linarith [renewal_union_bound m (t-(h+1)),mul_le_mul_of_nonneg_right ht (fair_pos m).le]

def truncate (t : ℕ) := t/1000000

lemma truncate_bounds {t : ℕ} (ht : 3000000 ≤ t) :
    3 ≤ truncate t ∧ Narrow (truncate t) t := by
  unfold truncate Narrow
  omega

lemma truncate_fair (t : ℕ) : fair (truncate t) ≤ 2 * two (-zeta*(t:ℝ)) := by
  have hh : (t:ℝ) ≤ 1000000*((truncate t:ℝ)+1) := by
    exact_mod_cast (show t ≤ 1000000*(truncate t+1) by unfold truncate; omega)
  have he : fair (truncate t) = two (-(truncate t:ℝ)) := by
    rw [two_neg,two_nat,fair,one_div,inv_pow]
  rw [he, ← two_one, ← two_add]
  apply two_mono
  unfold zeta
  linarith

lemma truncate_tail :
    ∀ᶠ t : ℕ in atTop, ((t:ℝ)+1)*fair (truncate t) ≤ 2*two (-earlyExponent*t) := by
  have hc : earlyExponent ≤ zeta/2 := by
    have h₁ : markovRate zeta ≤ 1/10 := min_le_left _ _
    have h₂ : earlyExponent ≤ tailRate zeta/4 := min_le_right _ _
    unfold tailRate at h₂
    linarith [zeta_pos, mul_le_mul_of_nonneg_right h₁ zeta_pos.le]
  filter_upwards [absorb_linear earlyExponent_pos] with t ht
  calc
    _ ≤ two (earlyExponent*t) * (2*two (-zeta*t)) :=
      mul_le_mul ht (truncate_fair t) (fair_pos _).le (two_pos _).le
    _ = 2 * two ((earlyExponent-zeta)*t) := by rw [sub_mul,two_sub,neg_mul,two_neg]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (two_mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))) (by norm_num)

lemma truncate_complement :
    ∀ᶠ X : ℕ in atTop, ∀ a : ℕ,
      let t := horizon X
      let k := truncate t + 1
      (X:ℝ) - B a X t k ≤ 8*two (-earlyExponent*t)*X ∧
      (X:ℝ)/2 ≤ B a X t k := by
  have hsmall : ∀ᶠ X : ℕ in atTop, two (-earlyExponent*(horizon X:ℝ)) < 1/16 :=
    ((two_tends_zero earlyExponent_pos).comp horizon_atTop).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/16 by norm_num))
  filter_upwards [eventually_large 3000000, early_B_error,
    horizon_atTop.eventually truncate_tail, hsmall] with X ht he hu hs
  intro a
  let t := horizon X
  let m := truncate t
  have hm : Narrow m t := (truncate_bounds ht).2
  have hx : 0 ≤ (X:ℝ) := Nat.cast_nonneg _
  have h₀ := (abs_le.mp (he a m hm)).1
  change -(6*two (-0.019*(t:ℝ))*baseSize X t m) ≤
    (B a X t (m+1):ℝ)-(X:ℝ)*waitingMass m t at h₀
  have hb : baseSize X t m ≤ X :=
    mul_le_of_le_one_right hx (pow_le_one₀ (root_pos m).le
      (root_lt_one (by have := hm.1; omega)).le)
  have h₁ : two (-0.019*(t:ℝ)) ≤ two (-earlyExponent*(t:ℝ)) :=
    two_mono (mul_le_mul_of_nonneg_right (by linarith [earlyExponent_le]) (Nat.cast_nonneg _))
  have h₂ : two (-0.019*(t:ℝ))*baseSize X t m ≤ two (-earlyExponent*(t:ℝ))*X :=
    (mul_le_mul_of_nonneg_left hb (two_pos _).le).trans (mul_le_mul_of_nonneg_right h₁ hx)
  have h₃ : 1 - 2*two (-earlyExponent*(t:ℝ)) ≤ waitingMass m t := by
    change ((t:ℝ)+1)*fair m ≤ 2*two (-earlyExponent*(t:ℝ)) at hu
    linarith [initial_union_bound m t]
  have h₄ : (X:ℝ) - B a X t (m+1) ≤ 8*two (-earlyExponent*(t:ℝ))*X := by
    linarith [mul_le_mul_of_nonneg_left h₃ hx]
  refine ⟨h₄,?_⟩
  change (X:ℝ)/2 ≤ B a X t (m+1)
  change two (-earlyExponent*(t:ℝ)) < 1/16 at hs
  linarith [mul_le_mul_of_nonneg_right hs.le hx]

lemma down_mono_extra (a X : ℕ) {k k' : ℕ} (h : k ≤ k') :
    ((downExceptions a X k').card:ℝ) ≤ (downExceptions a X k).card +
      ((X:ℝ) - B a X (horizon X) k) := by
  let I := interval a X
  let S := waitingSet a X (horizon X) k
  have hi : S ⊆ I := Finset.filter_subset _ _
  have he : downExceptions a X k' ⊆ downExceptions a X k ∪ (I \ S) := by
    intro x hx
    obtain ⟨hw,hx⟩ := Finset.mem_filter.mp hx
    rcases em (x ∈ S) with hs|hs
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,hx⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1,hs⟩)
  have hb := (Finset.card_le_card he).trans (Finset.card_union_le _ _)
  have hc := Finset.card_sdiff_add_card_eq_card hi
  have hd : I.card = X := card_interval _ _
  have hg : (downExceptions a X k').card + S.card ≤ (downExceptions a X k).card + X := by
    omega
  have hg' : ((downExceptions a X k').card:ℝ)+(S.card:ℝ) ≤
      ((downExceptions a X k).card:ℝ)+X := by exact_mod_cast hg
  change ((downExceptions a X k').card:ℝ) ≤ ((downExceptions a X k).card:ℝ)+
    ((X:ℝ)-(S.card:ℝ))
  linarith

/-- The k ≥ 4 conclusion at the single time j = L.  The additional
    range L < j ≤ 2L in (7) needs the later Fourier estimates. -/
theorem switch_at_L_down :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop, ∀ a k : ℕ, 0 < a → 4 ≤ k →
      0 < B a X (horizon X) k ∧ ((downExceptions a X k).card:ℝ)/B a X (horizon X) k ≤
        160*(X:ℝ)^(-η) := by
  refine ⟨earlyExponent,earlyExponent_pos,?_⟩
  filter_upwards [narrow_down, truncate_complement, eventually_large 3000000,
    eventually_ge_atTop 1] with X hdown hc ht hX
  intro a k _ha hk
  let t := horizon X
  let m := min (k-1) (truncate t)
  have htr := truncate_bounds ht
  have hm' : 3 ≤ m := le_min (by omega) htr.1
  have hmk : m+1 ≤ k := by dsimp [m]; omega
  have hm : Narrow m t := ⟨by omega,(Nat.mul_le_mul_left _ (min_le_right _ _)).trans htr.2.2⟩
  obtain ⟨hp,hb⟩ := hdown a m hm' hm
  have hmono : B a X t (m+1) ≤ B a X t k :=
    Finset.card_le_card (waiting_subset a X t hmk)
  have hkpos : 0 < B a X t k := hp.trans_le hmono
  have hX' : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hpow : 0 ≤ (X:ℝ)^(-earlyExponent) := by positivity
  have hreal : (B a X t (m+1):ℝ) ≤ B a X t k := by exact_mod_cast hmono
  have hsmall : ((downExceptions a X (m+1)).card:ℝ) ≤
      144*(X:ℝ)^(-earlyExponent)*B a X t k :=
    hb.trans (mul_le_mul_of_nonneg_left hreal (by positivity))
  have hbig : ((downExceptions a X k).card:ℝ) ≤
      160*(X:ℝ)^(-earlyExponent)*B a X t k := by
    by_cases he : m+1=k
    · rw [he] at hsmall
      exact hsmall.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) hpow) (Nat.cast_nonneg _))
    have hmt : m = truncate t := by dsimp [m] at *; omega
    have hcov := hc a
    change (X:ℝ) - B a X t (truncate t+1) ≤ 8*two (-earlyExponent*t)*X ∧
      (X:ℝ)/2 ≤ B a X t (truncate t+1) at hcov
    rw [← hmt] at hcov
    have h₁ := (hcov.2.trans hreal)
    have h₂ := two_to_X (X:=X) (t:=t) (by change 3000000 ≤ t at ht; omega) rfl earlyExponent_pos
    have h₃ := mul_le_mul_of_nonneg_right h₂ hX'.le
    have h₄ := mul_le_mul_of_nonneg_left h₁ hpow
    have ha := down_mono_extra a X hmk
    change ((downExceptions a X k).card:ℝ) ≤ ((downExceptions a X (m+1)).card:ℝ) +
      ((X:ℝ)-B a X t (m+1)) at ha
    linarith [hcov.1]
  exact ⟨hkpos,(div_le_iff₀ (by exact_mod_cast hkpos)).mpr hbig⟩

end Hailstone
end
