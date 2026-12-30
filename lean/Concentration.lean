import ShortInterval

/-!
# Exponential concentration of tilted tile lengths, (17) and (18)
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

lemma mean_range {m : ℕ} (hm : 2 ≤ m) : 1 ≤ meanGap m ∧ meanGap m ≤ 2 := by
  have hl := mean_mono (by decide : 0 < (2:ℕ)) hm
  have hu := (mean_bounds (m:=m) (by omega)).2
  exact ⟨by linarith [mean_two.1],by linarith [fair_pos m]⟩

lemma exp_quadratic (x : ℝ) :
    Real.exp x ≤ 1+x+x^2*Real.exp |x| := by
  have he : 1 ≤ Real.exp |x| := Real.one_le_exp_iff.mpr (abs_nonneg _)
  have hpos := Real.exp_pos |x|
  by_cases h : |x| ≤ 1
  · have hh := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h)
    linarith [le_mul_of_one_le_right (sq_nonneg x) he]
  · rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx] at h ⊢
      have hsq : 1 ≤ x^2 := by nlinarith [lt_of_not_ge h]
      linarith [le_mul_of_one_le_left (Real.exp_pos x).le hsq]
    · rw [abs_of_nonpos hx] at h
      have hsq : -x ≤ x^2 := by nlinarith [lt_of_not_ge h]
      linarith [le_mul_of_one_le_right (sq_nonneg x) he, Real.exp_le_one_iff.mpr hx]

lemma moment_geom (m : ℕ) :
    (∑ i ∈ Finset.range m, ((i:ℝ)+1)^2*(2/3:ℝ)^(i+1)) ≤ 30 := by
  have he (n : ℕ) : (∑ i ∈ Finset.range n, ((i:ℝ)+1)^2*(2/3:ℝ)^(i+1)) =
      30 - (2/3:ℝ)^n * (2*(n:ℝ)^2+12*n+30) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,Nat.cast_succ,pow_succ (2/3:ℝ) n]
      ring
  rw [he]
  exact sub_le_self _ (by positivity)

lemma small_rate {m : ℕ} (hm : 2 ≤ m) :
    rM m * Real.exp (1/10) ≤ 2/3 := by
  obtain ⟨hp,hu⟩ := rM_bounds hm
  have he := Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)
  have h := mul_le_mul_of_nonneg_left he hp.le
  linarith

lemma one_moment_cost {m a : ℕ} {s : ℝ} (hm : 2 ≤ m) (ha : 1 ≤ a)
    (hs : |s| ≤ 1/10) :
    tileProb m a * Real.exp (s*((a:ℝ)-meanGap m)) ≤
      tileProb m a + s*(tileProb m a*((a:ℝ)-meanGap m)) +
      2*s^2*((a:ℝ)^2*(2/3:ℝ)^a) := by
  let d := (a:ℝ)-meanGap m
  obtain ⟨hl,hu⟩ := mean_range hm
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have hd : |d| ≤ (a:ℝ) := by
    unfold d
    apply abs_le.mpr
    constructor <;> linarith
  have hsq : d^2 ≤ (a:ℝ)^2 := sq_le_sq.mpr (hd.trans (le_abs_self _))
  have h₀ : |s*d| ≤ (a:ℝ)*(1/10) := by
    rw [abs_mul,mul_comm (a:ℝ)]
    exact mul_le_mul hs hd (abs_nonneg _) (by norm_num)
  have hp := prob_pos m a
  have hr := (rM_bounds hm).1
  have hw := root_pos m
  have hw' : (1:ℝ)/2 ≤ omegaM m := by
    linarith [root_mono (by decide : 0 < (2:ℕ)) hm,omega_two.1]
  have h₁ : tileProb m a * Real.exp |s*d| ≤ 2*(2/3:ℝ)^a := by
    calc
      _ ≤ tileProb m a * Real.exp ((a:ℝ)*(1/10)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₀) hp.le
      _ = (rM m * Real.exp (1/10))^a / omegaM m := by
        rw [tile_prob_formula, Real.exp_nat_mul, mul_pow, div_mul_eq_mul_div]
      _ ≤ (2/3:ℝ)^a / omegaM m :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀
          (mul_pos hr (Real.exp_pos _)).le (small_rate hm) _) hw.le
      _ ≤ _ := (div_le_iff₀ hw).mpr (by
        linarith [mul_le_mul_of_nonneg_left hw' (show (0:ℝ) ≤ (2/3:ℝ)^a by positivity)])
  have h₂ := mul_le_mul hsq h₁ (mul_pos hp (Real.exp_pos _)).le (sq_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg s)
  have h₄ := mul_le_mul_of_nonneg_left (exp_quadratic (s*d)) hp.le
  change tileProb m a * Real.exp (s*d) ≤
    tileProb m a + s*(tileProb m a*d) + 2*s^2*((a:ℝ)^2*(2/3:ℝ)^a)
  linarith only [h₃,h₄]

/-- The quadratic log-mgf estimate in the proof of (17), with a
    numerical constant independent of the cap m. -/
lemma gap_mgf {m : ℕ} {s : ℝ} (hm : 2 ≤ m) (hs : |s| ≤ 1/10) :
    (∑ i ∈ Finset.range m, tileProb m (i+1) *
      Real.exp (s*(((i:ℝ)+1)-meanGap m))) ≤ Real.exp (60*s^2) := by
  have hm' : 0 < m := by omega
  have h₀ : (∑ i ∈ Finset.range m, tileProb m (i+1)*(((i:ℝ)+1)-meanGap m)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, paper_eq_eight hm',one_mul]
    have he : (∑ i ∈ Finset.range m, tileProb m (i+1)*((i:ℝ)+1)) = meanGap m := by
      rw [mean_eq]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [he, sub_self]
  calc
    _ ≤ ∑ i ∈ Finset.range m, (tileProb m (i+1) +
         s*(tileProb m (i+1)*(((i:ℝ)+1)-meanGap m)) +
         2*s^2*(((i:ℝ)+1)^2*(2/3:ℝ)^(i+1))) := by
      refine Finset.sum_le_sum ?_
      intro i _
      simpa only [Nat.cast_add,Nat.cast_one] using
        one_moment_cost hm (show 1 ≤ i+1 by omega) hs
    _ ≤ 1+60*s^2 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h₀, paper_eq_eight hm',
        mul_zero, add_zero]
      linarith [mul_le_mul_of_nonneg_left (moment_geom m) (show 0 ≤ 2*s^2 by positivity)]
    _ ≤ _ := by linarith [Real.add_one_le_exp (60*s^2)]

/-! ## Markov's inequality at all relevant prefixes -/

def deviation (m j : ℕ) (v : Tiles) : ℝ :=
  ((v.take j).sum:ℝ) - ((v.take j).length:ℝ) * meanGap m

lemma deviation_cons (m i j : ℕ) (v : Tiles) :
    deviation m (j+1) ((i+1)::v) = ((i:ℝ)+1-meanGap m) + deviation m j v := by
  simp only [deviation,List.take_succ_cons,List.sum_cons,List.length_cons,
    Nat.cast_add,Nat.cast_one]
  ring

/-- A path shorter than j keeps its final partial sum. Conditioning on
    its first tile preserves the mgf upper bound at the stopped prefix. -/
lemma prefix_mgf {m : ℕ} {s : ℝ} (hm : 2 ≤ m) (hs : |s| ≤ 1/10) (r j : ℕ) :
    (∑ v ∈ paths m r, pathMass m v * Real.exp (s * deviation m j v)) ≤
      Real.exp ((j:ℝ) * (60*s^2)) := by
  induction j generalizing r with
  | zero =>
    have hp := path_normalization (m:=m) (by omega) r
    simp [deviation,hp]
  | succ j ih =>
    by_cases hr : r = 0
    · rw [hr, paths_zero, Finset.sum_singleton]
      have he : deviation m (j+1) [] = 0 := by simp [deviation]
      rw [pathMass_nil,he,mul_zero,Real.exp_zero,mul_one]
      exact Real.one_le_exp_iff.mpr (by positivity)
    rw [sum_paths m (Nat.pos_of_ne_zero hr)]
    calc
      _ ≤ ∑ i ∈ Finset.range m,
          (tileProb m (i+1)*Real.exp (s*((i:ℝ)+1-meanGap m))) *
          Real.exp ((j:ℝ)*(60*s^2)) := by
        refine Finset.sum_le_sum ?_
        intro i _
        have h := ih (r-(i+2))
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h
          (mul_pos (prob_pos m (i+1)) (Real.exp_pos (s*((i:ℝ)+1-meanGap m)))).le)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum ?_
        intro v _
        rw [pathMass_cons,deviation_cons,mul_add,Real.exp_add]
        exact le_of_eq (by ring)
      _ ≤ Real.exp (60*s^2) * Real.exp ((j:ℝ)*(60*s^2)) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (gap_mgf hm hs) (Real.exp_nonneg _)
      _ = _ := by
        rw [← Real.exp_add,Nat.cast_succ]
        congr 1
        ring

def markovRate (ε : ℝ) := min (1/10) (ε/120)
def tailRate (ε : ℝ) := markovRate ε * ε / 2

lemma markovRate_pos {ε : ℝ} (he : 0 < ε) : 0 < markovRate ε :=
  lt_min (by norm_num) (by positivity)

lemma tailRate_pos {ε : ℝ} (he : 0 < ε) : 0 < tailRate ε :=
  div_pos (mul_pos (markovRate_pos he) he) (by norm_num)

lemma markovRate_small {ε : ℝ} (he : 0 < ε) :
    |markovRate ε| ≤ 1/10 := by
  rw [abs_of_pos (markovRate_pos he)]
  exact min_le_left _ _

def prefixCost (ε : ℝ) (n : ℕ) (d : ℝ) : ℝ :=
  Real.exp (markovRate ε*d - markovRate ε*ε*n) +
  Real.exp ((-markovRate ε)*d - markovRate ε*ε*n)

lemma prefixCost_nonneg (ε : ℝ) (n : ℕ) (d : ℝ) : 0 ≤ prefixCost ε n d :=
  add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)

lemma prefixCost_detects {ε d : ℝ} {n : ℕ} (hε : 0 < ε)
    (h : ε*n < |d|) : 1 ≤ prefixCost ε n d := by
  have hp := markovRate_pos hε
  unfold prefixCost
  rcases le_total 0 d with hd|hd
  · rw [abs_of_nonneg hd] at h
    refine le_trans ?_ (le_add_of_nonneg_right (Real.exp_nonneg _))
    exact Real.one_le_exp_iff.mpr (by linarith [mul_le_mul_of_nonneg_left h.le hp.le])
  · rw [abs_of_nonpos hd] at h
    refine le_trans ?_ (le_add_of_nonneg_left (Real.exp_nonneg _))
    exact Real.one_le_exp_iff.mpr (by linarith [mul_le_mul_of_nonneg_left h.le hp.le])

lemma partial_tail {m n j : ℕ} {ε s : ℝ} (hm : 2 ≤ m) (hε : 0 < ε) (hj : j ≤ n)
    (hs : s = markovRate ε ∨ s = -markovRate ε) (r : ℕ) :
    (∑ v ∈ paths m r, pathMass m v *
      Real.exp (s * deviation m j v - markovRate ε*ε*n)) ≤
      Real.exp (-tailRate ε*(n:ℝ)) := by
  have hs' : |s| ≤ 1/10 := by
    rcases hs with he|he <;> rw [he] <;> simpa only [abs_neg] using markovRate_small hε
  have heq : s^2 = (markovRate ε)^2 := by rcases hs with h|h <;> rw [h] <;> ring
  have h₀ := markovRate_pos hε
  have h₁ : markovRate ε ≤ ε/120 := min_le_right _ _
  have h₂ : 60*s^2 ≤ markovRate ε*ε/2 := by
    rw [heq]
    linarith [mul_le_mul_of_nonneg_left h₁ h₀.le]
  have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj
  have h₃ := mul_le_mul hj' h₂ (by positivity) (Nat.cast_nonneg n)
  simp only [Real.exp_sub, ← mul_div_assoc, ← Finset.sum_div]
  refine (div_le_div_of_nonneg_right (prefix_mgf hm hs' r j) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_sub,Real.exp_le_exp,tailRate]
  linarith

def regular (m n : ℕ) (ε : ℝ) (v : Tiles) : Prop :=
  ∀ j ≤ n, |deviation m j v| ≤ ε*n

/-- Equation (17) on the prefix of the independent sequence needed for
    the stopping rule.  The polynomial prefactor comes from the union
    over j and is absorbed separately. -/
theorem tilted_maximal {m : ℕ} {ε : ℝ} (hm : 2 ≤ m) (hε : 0 < ε) (r n : ℕ) :
    (∑ v ∈ paths m r with ¬ regular m n ε v, pathMass m v) ≤
      ((n:ℝ)+1)*2*Real.exp (-tailRate ε*(n:ℝ)) := by
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ v ∈ paths m r, ∑ j ∈ Finset.range (n+1),
          pathMass m v * prefixCost ε n (deviation m j v) := by
      refine Finset.sum_le_sum ?_
      intro v _
      have hp := (pathMass_pos m v).le
      have hn : ∀ j ∈ Finset.range (n+1),
          0 ≤ pathMass m v * prefixCost ε n (deviation m j v) :=
        fun j _ => mul_nonneg hp (prefixCost_nonneg _ _ _)
      by_cases hv : ¬ regular m n ε v
      · rw [if_pos hv]
        unfold regular at hv
        push_neg at hv
        obtain ⟨j,hj,hd⟩ := hv
        exact (le_mul_of_one_le_right hp (prefixCost_detects hε hd)).trans
          (Finset.single_le_sum hn (Finset.mem_range.mpr (by omega : j < n+1)))
      · rw [if_neg hv]
        exact Finset.sum_nonneg hn
    _ ≤ ∑ _j ∈ Finset.range (n+1), 2 * Real.exp (-tailRate ε*(n:ℝ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum ?_
      intro j hj
      have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      simp only [prefixCost, mul_add, Finset.sum_add_distrib]
      rw [two_mul]
      exact add_le_add (partial_tail hm hε hj' (Or.inl rfl) r)
        (partial_tail hm hε hj' (Or.inr rfl) r)
    _ = _ := by simp [mul_assoc]

/-! ## Excluding the atypical paths, uniformly in the cap -/

def badPackets (m t : ℕ) : Finset Packet :=
  (packets m t).filter fun z => ¬ regular m t zeta z.2

def unionLoss (t : ℕ) : ℝ := ((t:ℝ)+1)*2*Real.exp (-tailRate zeta*(t:ℝ))

lemma unionLoss_pos (t : ℕ) : 0 < unionLoss t := by unfold unionLoss; positivity
lemma zeta_pos : 0 < zeta := by norm_num [zeta]

lemma bad_paths_reference {m : ℕ} (hm : 2 ≤ m) (t r : ℕ) :
    (∑ v ∈ paths m r with ¬ regular m t zeta v, fair v.sum) ≤
      2*unionLoss t*renewal m r := by
  have hw := root_pos m
  have hm' : 0 < m := by omega
  have hh : (∑ v ∈ paths m r with ¬ regular m t zeta v, pathMass m v) ≤ unionLoss t :=
    tilted_maximal hm zeta_pos r t
  calc
    _ ≤ ∑ v ∈ paths m r with ¬ regular m t zeta v, omegaM m^r * pathMass m v := by
      refine Finset.sum_le_sum ?_
      intro v hv
      have hl := (path_stats (Finset.mem_filter.mp hv).1).2.2.1
      rw [path_tilt m]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hw.le (root_lt_one hm').le hl) (pathMass_pos m v).le
    _ ≤ omegaM m^r * unionLoss t := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hh (pow_pos hw _).le
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_left (renewal_bounds hm' r).1 (unionLoss_pos t).le]

lemma bad_packet_mass {m : ℕ} (hm : 2 ≤ m) (t : ℕ) :
    refMass (badPackets m t) ≤ 4 * unionLoss t * omegaM m^t := by
  rw [refMass,badPackets,Finset.sum_filter,sum_packets]
  calc
    _ ≤ 2*unionLoss t*waitingMass m t := by
      rw [waitingMass, Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro h hh
      have hl := Nat.le_of_lt_succ (Finset.mem_range.mp hh)
      let r := t-(h+1)
      calc
        _ = fair (h+1) * ∑ v ∈ paths m r with ¬ regular m t zeta v, fair v.sum := by
          rw [Finset.sum_filter,Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro v hv
          have he := packet_mass (m:=m) (t:=t) (h:=h) (v:=v) (mem_packets.mpr ⟨hl,hv⟩)
          change (if ¬ regular m t zeta v then packetMass (h,v) else 0) = _
          rw [he,mul_ite,mul_zero]
        _ ≤ fair (h+1)*(2*unionLoss t*renewal m r) :=
          mul_le_mul_of_nonneg_left (bad_paths_reference hm _ _) (fair_pos _).le
        _ = _ := by unfold r; ring
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_left (waiting_scale hm t).2 (unionLoss_pos t).le]

lemma big_bad_count :
    ∀ᶠ X : ℕ in atTop, ∀ a m : ℕ, Narrow m (horizon X) →
      ((selected a X (badPackets m (horizon X))).card:ℝ) ≤
        (6*two (-0.019*(horizon X:ℝ)) + 4*unionLoss (horizon X))*baseSize X (horizon X) m := by
  filter_upwards [early_rounding] with X he
  intro a m hm
  have hE : badPackets m (horizon X) ⊆ packets m (horizon X) := Finset.filter_subset _ _
  have h1 := (abs_le.mp (he a m hm _ hE)).2
  have h2 := mul_le_mul_of_nonneg_left (bad_packet_mass hm.1 (horizon X))
    (Nat.cast_nonneg X : 0 ≤ (X:ℝ))
  unfold baseSize at h1 ⊢
  linarith

def earlyExponent := min (0.001:ℝ) (tailRate zeta / 4)

lemma earlyExponent_pos : 0 < earlyExponent :=
  lt_min (by norm_num) (div_pos (tailRate_pos zeta_pos) (by norm_num))

lemma earlyExponent_le : earlyExponent ≤ 0.001 := min_le_left _ _

lemma unionLoss_bound :
    ∀ᶠ t : ℕ in atTop, unionLoss t ≤ 2*two (-earlyExponent*(t:ℝ)) := by
  have he := earlyExponent_pos
  have h₀ : earlyExponent ≤ tailRate zeta / 4 := min_le_right _ _
  have h₁ : earlyExponent * Real.log 2 ≤ earlyExponent :=
    mul_le_of_le_one_right he.le (by linarith [Real.log_two_lt_d9])
  filter_upwards [absorb_linear he] with t ht
  have h : -tailRate zeta*(t:ℝ) ≤ (-2*earlyExponent*(t:ℝ)) * Real.log 2 := by
    have h₂ : 2*earlyExponent*Real.log 2 ≤ tailRate zeta := by linarith
    linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg t : 0 ≤ (t:ℝ))]
  have ht' : Real.exp (-tailRate zeta*(t:ℝ)) ≤ two (-2*earlyExponent*t) :=
    Real.exp_le_exp.mpr h
  calc
    _ ≤ two (earlyExponent*t)*2 * two (-2*earlyExponent*t) :=
      mul_le_mul (mul_le_mul_of_nonneg_right ht (by norm_num)) ht'
        (Real.exp_nonneg _) (mul_nonneg (two_pos _).le (by norm_num))
    _ = 2*(two (earlyExponent*t) * two (-2*earlyExponent*t)) := by ring
    _ = _ := by rw [← two_add, show earlyExponent*(t:ℝ) + -2*earlyExponent*t =
        -earlyExponent*(t:ℝ) by ring]

lemma two_to_X {X t : ℕ} (ht : 0 < t) (htX : t = horizon X)
    {c : ℝ} (hc : 0 < c) : two (-c*(t:ℝ)) ≤ (X:ℝ)^(-c) := by
  obtain ⟨hu,_,hx⟩ := horizon_bounds ht htX
  have hX : 0 < (X:ℝ) := by exact_mod_cast hx
  have h₂ : (X:ℝ) ≤ (2:ℝ)^t := by exact_mod_cast hu
  have hlog := Real.log_le_log hX h₂
  rw [Real.log_pow] at hlog
  rw [two,Real.rpow_def_of_pos hX,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hlog hc.le]

/-! ## Lemma 4, the simultaneous conditions in (18) -/

def Typical (m X t x : ℕ) : Prop :=
  (X:ℝ)^(0.8:ℝ) ≤ x ∧
  ∃ h : ℕ, ∃ v : Tiles, (h,v) ∈ packets m t ∧ Reads (packetWord (h,v)) x ∧
    (∀ j ≤ v.length, |deviation m j v| ≤ zeta*t) ∧
    |(v.length:ℝ) - (t:ℝ)/(1+meanGap m)| ≤ 3*zeta*t

def atypical (a X t m : ℕ) : Finset ℕ :=
  (waitingSet a X t (m+1)).filter fun x => ¬ Typical m X t x

lemma path_length_le {m t h : ℕ} {v : Tiles} (hm : Narrow m t)
    (hz : (h,v) ∈ packets m t) : v.length ≤ t := by
  obtain ⟨hl,ho,_,_,_⟩ := path_stats (mem_packets.mp hz).2
  have hc := counts (tileWord v)
  have hs := (packet_cylinder_size hz hm.lt).1
  rw [packet_length hz] at hs
  have hh := hm.lt
  omega

lemma K_close {m t h : ℕ} {v : Tiles} (hm : Narrow m t)
    (hz : (h,v) ∈ packets m t) (hv : regular m t zeta v) :
    |(v.length:ℝ) - (t:ℝ)/(1+meanGap m)| ≤ 3*zeta*t := by
  have hh := (mem_packets.mp hz).1
  obtain ⟨_,hl,hu⟩ := packet_cylinder_size hz hm.lt
  have h₀ : (t:ℝ) ≤ (v.sum:ℝ)+v.length+2*m := by
    exact_mod_cast (show t ≤ v.sum+v.length+2*m by
      have := hm.1
      unfold duration at hl
      omega)
  have h₁ : (v.sum:ℝ)+v.length ≤ (t:ℝ)+m := by
    exact_mod_cast (show v.sum+v.length ≤ t+m by unfold duration at hu; omega)
  have h₂ := hv v.length (path_length_le hm hz)
  rw [deviation, List.take_length] at h₂
  have h₃ : |(v.length:ℝ)*(1+meanGap m)-t| ≤ 3*zeta*t := by
    obtain ⟨ha,hb⟩ := abs_le.mp h₂
    apply abs_le.mpr
    constructor <;> linarith [hm.cap, (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
  have hden : 1 ≤ 1+meanGap m := by linarith [(mean_range hm.1).1]
  have hpos : 0 < 1+meanGap m := zero_lt_one.trans_le hden
  have he : (v.length:ℝ) - (t:ℝ)/(1+meanGap m) =
      ((v.length:ℝ)*(1+meanGap m)-t)/(1+meanGap m) := by
    field_simp <;> ring
  rw [he,abs_div,abs_of_pos hpos]
  exact (div_le_iff₀ hpos).mpr
    (h₃.trans (le_mul_of_one_le_right ((abs_nonneg _).trans h₃) hden))

lemma atypical_cover (a X : ℕ) {m t : ℕ} (hm : Narrow m t) :
    atypical a X t m ⊆
      Finset.range ⌈(X:ℝ)^(0.8:ℝ)⌉₊ ∪ selected a X (badPackets m t) := by
  intro x hx
  obtain ⟨hw,hn⟩ := Finset.mem_filter.mp hx
  obtain ⟨hi,hw⟩ := Finset.mem_filter.mp hw
  obtain ⟨⟨h,v⟩,hz,hr⟩ := (waiting_code m t x (Nat.zero_lt_of_lt hm.lt)).mp hw
  apply Finset.mem_union.mpr
  rcases lt_or_ge (x:ℝ) ((X:ℝ)^(0.8:ℝ)) with hs|hs
  · exact Or.inl (Finset.mem_range.mpr (Nat.lt_ceil.mpr hs))
  right
  have hb : ¬ regular m t zeta v := by
    intro hv
    exact hn ⟨hs,h,v,hz,hr,fun j hj => hv j (hj.trans (path_length_le hm hz)),
      K_close hm hz hv⟩
  exact Finset.mem_biUnion.mpr ⟨(h,v), Finset.mem_filter.mpr ⟨hz,hb⟩,
    mem_packetStarts.mpr ⟨hi,hr⟩⟩

lemma X_pow_upper {t X : ℕ} (ht : 0 < t) (htX : t = horizon X)
    {c : ℝ} (hc : 0 ≤ c) : (X:ℝ)^c ≤ two (c*t) := by
  have hx : (X:ℝ) ≤ (2:ℝ)^t := by exact_mod_cast (horizon_bounds ht htX).1
  calc
    _ ≤ ((2:ℝ)^t)^c := Real.rpow_le_rpow (Nat.cast_nonneg _) hx hc
    _ = _ := by rw [two_rpow, mul_comm c, Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]

lemma small_starts {m t X : ℕ} (hm : Narrow m t) (htX : t = horizon X) :
    (⌈(X:ℝ)^(0.8:ℝ)⌉₊:ℝ) ≤ 4*two (-0.02*(t:ℝ))*baseSize X t m := by
  have ht := Nat.zero_lt_of_lt hm.lt
  have hu := X_pow_upper ht htX (show (0:ℝ) ≤ 0.8 by norm_num)
  have hl : 1 ≤ two (0.8*(t:ℝ)) := by
    rw [← two_zero]
    exact two_mono (by positivity)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ (X:ℝ)^(0.8:ℝ) by positivity)
  calc
    _ ≤ 2*two (0.8*(t:ℝ)) := by linarith
    _ = 2*two (-0.02*(t:ℝ))*two (0.82*(t:ℝ)) := by
      rw [mul_assoc, ← two_add,show -0.02*(t:ℝ)+0.82*t=0.8*t by ring]
    _ ≤ 2*two (-0.02*(t:ℝ))*(2*baseSize X t m) :=
      mul_le_mul_of_nonneg_left (base_lower hm.1 ht htX)
        (mul_nonneg (by norm_num) (two_pos _).le)
    _ = _ := by ring

lemma atypical_count :
    ∀ᶠ X : ℕ in atTop, ∀ a m : ℕ, Narrow m (horizon X) →
      ((atypical a X (horizon X) m).card:ℝ) ≤
        18*two (-earlyExponent*(horizon X:ℝ))*baseSize X (horizon X) m := by
  filter_upwards [big_bad_count,horizon_atTop.eventually unionLoss_bound,eventually_ge_atTop 1]
    with X hb hu hx
  intro a m hm
  let t := horizon X
  have hpos : 0 < baseSize X t m := base_pos hx
  have hsub := (Finset.card_le_card (atypical_cover a X hm)).trans
    (Finset.card_union_le _ _)
  rw [Finset.card_range] at hsub
  have hsub' : ((atypical a X t m).card:ℝ) ≤
      (⌈(X:ℝ)^(0.8:ℝ)⌉₊:ℝ) + ((selected a X (badPackets m t)).card:ℝ) := by
    exact_mod_cast hsub
  have h₁ : two (-0.02*(t:ℝ)) ≤ two (-earlyExponent*(t:ℝ)) :=
    two_mono (mul_le_mul_of_nonneg_right (by linarith [earlyExponent_le]) (Nat.cast_nonneg _))
  have h₂ : two (-0.019*(t:ℝ)) ≤ two (-earlyExponent*(t:ℝ)) :=
    two_mono (mul_le_mul_of_nonneg_right (by linarith [earlyExponent_le]) (Nat.cast_nonneg _))
  have h₃ : 4*two (-0.02*(t:ℝ)) + (6*two (-0.019*(t:ℝ)) + 4*unionLoss t) ≤
      18*two (-earlyExponent*(t:ℝ)) := by
    change unionLoss t ≤ 2*two (-earlyExponent*(t:ℝ)) at hu
    linarith
  refine hsub'.trans ((add_le_add (small_starts (X:=X) hm rfl) (hb a m hm)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h₃ hpos.le

/-- Lemma 4. The same positive exponent works for all locations and
    all caps 2 ≤ m ≤ ζ L. Multiplication by B avoids a zero denominator. -/
theorem paper_lemma_four :
    ∀ᶠ X : ℕ in atTop, ∀ a m : ℕ, Narrow m (horizon X) →
      let t := horizon X
      baseSize X t m/8 ≤ (B a X t (m+1):ℝ) ∧
      (B a X t (m+1):ℝ) ≤ 3*baseSize X t m ∧
      ((atypical a X t m).card:ℝ) ≤
        144*(X:ℝ)^(-earlyExponent) * B a X t (m+1) := by
  filter_upwards [early_B,atypical_count] with X hB ha
  intro a m hm
  obtain ⟨hl,hu⟩ := hB a m hm
  refine ⟨hl,hu,(ha a m hm).trans ?_⟩
  have ht := Nat.zero_lt_of_lt hm.lt
  have hpow := two_to_X (X:=X) ht rfl earlyExponent_pos
  have hp := two_pos (-earlyExponent*(horizon X:ℝ))
  have h1 := mul_le_mul_of_nonneg_left hl hp.le
  have h2 := mul_le_mul_of_nonneg_right hpow
    (Nat.cast_nonneg (B a X (horizon X) (m+1)) : 0 ≤ (B a X (horizon X) (m+1):ℝ))
  linarith

end Hailstone
end
