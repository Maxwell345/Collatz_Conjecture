import Growth
import Frequency

/-!
# From L to 1.7L and the reduction for the longer interval, §6
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.

The unconditional first result is band_to_seventeen_tenths.
The longer conclusion band_from_overrun has the explicit extra input
OverrunEstimate, the large-deviation estimate (25).  The input is
not assumed globally or used in any result from §§1–4.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

def fairDev (f : ℕ) (w : Word) : ℝ := (ones (w.take f):ℝ) - (f:ℝ)/2
def fairMGF (n f : ℕ) (s : ℝ) :=
  ∑ w ∈ words n, fair n * Real.exp (s*fairDev f w)

lemma fair_total (n : ℕ) : (∑ _w ∈ words n, fair n) = 1 := by
  rw [Finset.sum_const,card_words,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,fair,← mul_pow]
  norm_num

lemma fairMGF_zero (n : ℕ) (s : ℝ) : fairMGF n 0 s = 1 := by
  simp only [fairMGF,fairDev,List.take_zero,ones_nil,Nat.cast_zero,zero_div,sub_zero,
    mul_zero,Real.exp_zero,mul_one,fair_total]

lemma fairMGF_nonneg (n f : ℕ) (s : ℝ) : 0 ≤ fairMGF n f s :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (fair_pos _).le (Real.exp_nonneg _)

lemma fairDev_cons (b : Bool) (f : ℕ) (w : Word) :
    fairDev (f+1) (b::w) = (if b then (1:ℝ)/2 else -1/2) + fairDev f w := by
  cases b <;> simp [fairDev] <;> ring

lemma fairMGF_step (n f : ℕ) (s : ℝ) :
    fairMGF (n+1) (f+1) s =
      ((Real.exp (s*(-1/2))+Real.exp (s*(1/2)))/2) * fairMGF n f s := by
  unfold fairMGF
  rw [words,Finset.sum_union (images_disjoint _ _),
    Finset.sum_image (cons_inj false).injOn,Finset.sum_image (cons_inj true).injOn,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro w _
  simp only [fair_succ,fairDev_cons,Bool.false_eq_true,↓reduceIte,mul_add,Real.exp_add]
  ring

lemma fairMGF_bound {s : ℝ} (hs : |s| ≤ 1) {n f : ℕ} (hf : f ≤ n) :
    fairMGF n f s ≤ Real.exp ((f:ℝ)*s^2) := by
  induction f generalizing n with
  | zero => simp [fairMGF_zero]
  | succ f ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h : (Real.exp (s*(-1/2))+Real.exp (s*(1/2)))/2 ≤ Real.exp (s^2) := by
        linarith [small_exp hs (show |(-1/2:ℝ)| ≤ 1 by norm_num),
          small_exp hs (show |(1/2:ℝ)| ≤ 1 by norm_num),Real.add_one_le_exp (s^2)]
      rw [fairMGF_step,Nat.cast_succ,add_mul,one_mul,Real.exp_add,
        mul_comm (Real.exp ((f:ℝ)*s^2))]
      exact mul_le_mul h (ih (by omega)) (fairMGF_nonneg _ _ _) (Real.exp_nonneg _)

def goodTail (t : ℕ) (w : Word) : Prop :=
  ∀ f ≤ w.length, fairDev f w ≤ 0.0001*(t:ℝ)

def tailWords (t n : ℕ) := (words n).filter (fun w => ¬ goodTail t w)
def testRate : ℝ := 0.00005
def freeLoss (t : ℕ) := ((t:ℝ)+1) * Real.exp (-(testRate^2)*(t:ℝ))

lemma freeLoss_pos (t : ℕ) : 0 < freeLoss t := by unfold freeLoss; positivity

lemma fair_tail_one {f n t : ℕ} (hf : f ≤ n) (hn : n ≤ t) :
    (∑ w ∈ words n, fair n *
      Real.exp (testRate*fairDev f w - 2*testRate^2*t)) ≤
      Real.exp (-(testRate^2)*(t:ℝ)) := by
  have hm := fairMGF_bound (s:=testRate) (by norm_num [testRate]) hf
  have ht : (f:ℝ) ≤ t := by exact_mod_cast hf.trans hn
  simp only [Real.exp_sub, ← mul_div_assoc, ← Finset.sum_div]
  refine (div_le_div_of_nonneg_right hm (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_sub,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg testRate)]

lemma fair_tail_max {n t : ℕ} (hn : n ≤ t) :
    ((tailWords t n).card:ℝ) * fair n ≤ freeLoss t := by
  let y (w : Word) (f : ℕ) :=
    fair n * Real.exp (testRate*fairDev f w - 2*testRate^2*t)
  have hn₀ (w : Word) (f : ℕ) : 0 ≤ y w f :=
    mul_nonneg (fair_pos _).le (Real.exp_nonneg _)
  calc
    _ = ∑ _w ∈ tailWords t n, fair n := by simp
    _ ≤ ∑ w ∈ words n, ∑ f ∈ Finset.range (n+1), y w f := by
      rw [tailWords,Finset.sum_filter]
      refine Finset.sum_le_sum ?_
      intro w hw
      split
      next h =>
        unfold goodTail at h
        push_neg at h
        obtain ⟨f,hf,hd⟩ := h
        rw [mem_words.mp hw] at hf
        have hh : 1 ≤ Real.exp (testRate*fairDev f w - 2*testRate^2*t) := by
          apply Real.one_le_exp_iff.mpr
          unfold testRate
          linarith
        have hle : fair n ≤ y w f := le_mul_of_one_le_right (fair_pos _).le hh
        exact hle.trans (Finset.single_le_sum (fun i _ => hn₀ w i)
          (Finset.mem_range.mpr (by omega : f < n+1)))
      next => exact Finset.sum_nonneg fun f _ => hn₀ w f
    _ ≤ ∑ _f ∈ Finset.range (n+1), Real.exp (-(testRate^2)*(t:ℝ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum ?_
      intro f hf
      exact fair_tail_one (Nat.le_of_lt_succ (Finset.mem_range.mp hf)) hn
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ,freeLoss]
      have hh : (n:ℝ) ≤ t := by exact_mod_cast hn
      exact mul_le_mul_of_nonneg_right (add_le_add hh le_rfl) (Real.exp_nonneg _)

lemma freeLoss_bound :
    ∀ᶠ t : ℕ in atTop, freeLoss t ≤ two (-earlyExponent*(t:ℝ)) := by
  have hsmall : earlyExponent ≤ 0.000000001 := by
    have he : earlyExponent ≤ tailRate zeta/4 := min_le_right _ _
    have hs : markovRate zeta ≤ zeta/120 := min_le_right _ _
    change earlyExponent ≤ (markovRate zeta * (1/1000000)/2)/4 at he
    change markovRate zeta ≤ (1/1000000)/120 at hs
    linarith
  have he := earlyExponent_pos
  have h₁ : earlyExponent * Real.log 2 ≤ earlyExponent :=
    mul_le_of_le_one_right he.le (by linarith [Real.log_two_lt_d9])
  have h₂ : 2*earlyExponent*Real.log 2 ≤ testRate^2 := by unfold testRate; linarith
  filter_upwards [absorb_linear he] with t ht
  unfold freeLoss
  refine (mul_le_mul_of_nonneg_right ht (Real.exp_nonneg _)).trans ?_
  rw [two,two,← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg t : 0 ≤ (t:ℝ))]

/-! ## Counting free tails in the original translated interval -/

def beforeEnd (z : Packet) := z.1 + z.2.sum
def suffixBits (t : ℕ) (z : Packet) (x : ℕ) :=
  bits (t-beforeEnd z) (T^[beforeEnd z] x)
def badSuffix (a X t : ℕ) (z : Packet) :=
  (packetStarts a X z).filter fun x => ¬ goodTail t (suffixBits t z x)
def shortBad (a X m t : ℕ) :=
  (packets m t).biUnion (badSuffix a X t)

lemma pre_length {m t : ℕ} {z : Packet} (hz : z ∈ packets m t) :
    (packetWord z).length = beforeEnd z + 1 := by
  rcases z with ⟨h,v⟩
  exact packet_length hz

lemma same_initial_bits {z : Packet} {x y t m : ℕ}
    (hz : z ∈ packets m t) (hx : Reads (packetWord z) x) (hy : Reads (packetWord z) y)
    (he : suffixBits t z x = suffixBits t z y) : bits t x = bits t y := by
  let n := beforeEnd z
  have hl : (packetWord z).length = n+1 := pre_length hz
  have hp : bits (n+1) x = bits (n+1) y := by
    rw [← hl]
    exact hx.trans hy.symm
  have hsm (i : ℕ) (hi : i ≤ n+1) : bits i x = bits i y := by
    rw [← read_prefix (x:=x) hi,← read_prefix (x:=y) hi, hp]
  rcases le_total t n with h|h
  · exact hsm _ (by omega)
  have e : t = n + (t-n) := by omega
  rw [e,bits_add,bits_add,hsm n (by omega)]
  exact congrArg (List.append (bits n y)) he

lemma suffix_inj {a X t m : ℕ} {z : Packet} (ht : 0 < t) (htX : t=horizon X)
    (hz : z ∈ packets m t) :
    Set.InjOn (suffixBits t z) (↑(badSuffix a X t z) : Set ℕ) := by
  intro x hx y hy he
  obtain ⟨h₁,h₁'⟩ := mem_packetStarts.mp (Finset.mem_filter.mp hx).1
  obtain ⟨h₂,h₂'⟩ := mem_packetStarts.mp (Finset.mem_filter.mp hy).1
  have hu := (horizon_bounds ht htX).1
  have hsub : interval a X ⊆ interval a (2^t) := by
    intro i hi
    obtain ⟨hl,hh⟩ := mem_interval.mp hi
    exact mem_interval.mpr ⟨hl,by omega⟩
  exact period_inj a t (hsub h₁) (hsub h₂) (same_initial_bits hz h₁' h₂' he)

lemma tail_card_bound (a : ℕ) {X t m : ℕ} {z : Packet} (ht : 0 < t)
    (htX : t=horizon X) (hz : z ∈ packets m t) :
    ((badSuffix a X t z).card:ℝ) ≤ 4*(X:ℝ)*freeLoss t * packetMass z := by
  let b := beforeEnd z
  let n := t-b
  have hmap : Set.MapsTo (suffixBits t z) (↑(badSuffix a X t z) : Set ℕ)
      (↑(tailWords t n) : Set Word) := by
    intro x hx
    have hn : (suffixBits t z x).length = n := bits_length _ _
    exact Finset.mem_filter.mpr ⟨mem_words.mpr hn,(Finset.mem_filter.mp hx).2⟩
  have hc : ((badSuffix a X t z).card:ℝ) ≤ (tailWords t n).card := by
    exact_mod_cast Finset.card_le_card_of_injOn _ hmap (suffix_inj ht htX hz)
  have hp := freeLoss_pos t
  have hb : 0 < packetMass z := fair_pos _
  by_cases h : b ≤ t
  · have hi := fair_tail_max (show n ≤ t from Nat.sub_le _ _)
    have he : (2:ℝ)^t*2*packetMass z * fair n = 1 := by
      rw [packetMass,pre_length hz, mul_assoc, mul_assoc, fair,fair,← pow_add]
      change (2:ℝ)^t * (2 * ((1/2:ℝ)^(b+1+n))) = 1
      rw [show b+1+n=t+1 by dsimp [n];omega,← mul_assoc,← pow_succ,← mul_pow]
      norm_num
    have hu : (2:ℝ)^t ≤ 2*X := by exact_mod_cast (horizon_bounds ht htX).2.1
    refine hc.trans ?_
    refine le_of_mul_le_mul_right ?_ (fair_pos n)
    refine hi.trans ?_
    calc
      freeLoss t = freeLoss t * ((2:ℝ)^t*2*packetMass z * fair n) := by rw [he,mul_one]
      _ ≤ freeLoss t * (2*(X:ℝ)*2*packetMass z * fair n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hu (by norm_num)) hb.le) (fair_pos _).le) hp.le
      _ = _ := by ring
  · have hnil : n = 0 := by unfold n; omega
    have hnone : tailWords t n = ∅ := by
      rw [hnil]
      have he : goodTail t [] := by
        intro f hf
        have hf' : f = 0 := by simpa using hf
        rw [hf']
        simp [fairDev]
        <;> positivity
      simp [tailWords,words,he]
    rw [hnone, Finset.card_empty, Nat.cast_zero] at hc
    exact hc.trans (by positivity)

/-- The extra factor of two allows the forced first one at the odd
    endpoint to be counted as an unrestricted fair input. -/
theorem paper_eq_twenty_three :
    ∀ᶠ X : ℕ in atTop, ∀ a m : ℕ, Narrow m (horizon X) →
      ((shortBad a X m (horizon X)).card:ℝ) ≤
        64*(X:ℝ)^(-earlyExponent) * B a X (horizon X) (m+1) := by
  filter_upwards [early_B,horizon_atTop.eventually freeLoss_bound,eventually_ge_atTop 1]
    with X hB hfree hX
  intro a m hm
  let t := horizon X
  have ht : 0 < t := Nat.zero_lt_of_lt hm.lt
  have hb : baseSize X t m / 8 ≤ (B a X t (m+1):ℝ) := (hB a m hm).1
  have hR := root_pos m
  have hF := freeLoss_pos t
  have h₁ : freeLoss t ≤ (X:ℝ)^(-earlyExponent) :=
    hfree.trans (two_to_X ht rfl earlyExponent_pos)
  have h₂ : 0 ≤ (X:ℝ)^(-earlyExponent) := by positivity
  have hnat : (shortBad a X m t).card ≤
      ∑ z ∈ packets m t, (badSuffix a X t z).card := Finset.card_biUnion_le
  have hh : ((shortBad a X m t).card:ℝ) ≤
      ∑ z ∈ packets m t, ((badSuffix a X t z).card:ℝ) := by exact_mod_cast hnat
  calc
    _ ≤ _ := hh
    _ ≤ ∑ z ∈ packets m t, 4*(X:ℝ)*freeLoss t * packetMass z :=
      Finset.sum_le_sum fun z hz => tail_card_bound a ht rfl hz
    _ = 4*(X:ℝ)*freeLoss t * waitingMass m t := by
      rw [← Finset.mul_sum,← packet_reference] <;> rfl
    _ ≤ 4*(X:ℝ)*freeLoss t * (2*omegaM m^t) :=
      mul_le_mul_of_nonneg_left (waiting_scale hm.1 t).2 (by positivity)
    _ = 8*freeLoss t*baseSize X t m := by unfold baseSize; ring
    _ ≤ 8*(X:ℝ)^(-earlyExponent)*(8*(B a X t (m+1):ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (by linarith)
        (base_pos (X:=X) (t:=t) (m:=m) hX).le (by positivity)
    _ = _ := by change _ = 64*(X:ℝ)^(-earlyExponent)*B a X t (m+1); ring

/-! ## The gain envelope between two ordinary times -/

def W (r x : ℕ) := ones (bits r x)
def readTime (r x : ℕ) := cost (bits r x)
def extendedLength (t : ℕ) := t + 11*t/100

lemma time_formula (r x : ℕ) : readTime r x = r + W r x := by
  rw [readTime,cost,bits_length] <;> rfl

lemma W_le (r x : ℕ) : W r x ≤ r := by
  have h := counts (bits r x)
  rw [bits_length] at h
  unfold W
  omega

lemma W_mono {i j : ℕ} (h : i ≤ j) (x : ℕ) : W i x ≤ W j x := by
  have he : bits j x = bits i x ++ bits (j-i) (T^[i] x) := by
    rw [← bits_add,Nat.add_sub_of_le h]
  rw [W,W,he,ones_append]
  exact Nat.le_add_right _ _

lemma N_at {r j x : ℕ} (h : j ≤ readTime r x) : ordinaryOnes j x ≤ W r x :=
  ((ordinary_monotone h x).1).trans_eq (ordinary_bits r x)

lemma gain_ceiling (j x : ℕ) :
    gain j x ≤ 2.585*(ordinaryOnes j x:ℝ) - j := by
  unfold gain
  linarith [mul_le_mul_of_nonneg_right theta_fine.2.le
    (Nat.cast_nonneg (ordinaryOnes j x) : 0 ≤ (ordinaryOnes j x:ℝ))]

/-- Equation (24): the parity bound, followed by a rational relaxation
    of the real coefficients of the gain envelope. -/
theorem paper_eq_twenty_four {r j x : ℕ} (h : readTime r x ≤ j) :
    ordinaryOnes j x ≤ W r x + (j-readTime r x+1)/2 ∧
    gain j x ≤ 0.2925*(j:ℝ) - 1.292*((r:ℝ)-W r x) + 2 := by
  let s := readTime r x
  have he : ordinaryOnes j x = W r x + ordinaryOnes (j-s) (C^[s] x) := by
    have e := ordinary_add s (j-s) x
    rw [Nat.add_sub_of_le h] at e
    rw [e]
    exact congrArg (fun n : ℕ => n + ordinaryOnes (j-s) (C^[s] x)) (ordinary_bits r x)
  have hl := ordinary_separation (j-s) (C^[s] x)
  have hs : s = r + W r x := time_formula _ _
  change s ≤ j at h
  have h₀ : 2*ordinaryOnes j x + r ≤ j + W r x + 1 := by omega
  have h₁ : 2*(ordinaryOnes j x:ℝ)+(r:ℝ) ≤ (j:ℝ)+W r x+1 := by exact_mod_cast h₀
  have h₂ : (W r x:ℝ) ≤ r := by exact_mod_cast W_le r x
  exact ⟨by change ordinaryOnes j x ≤ W r x + (j-s+1)/2; omega,
    by linarith [gain_ceiling j x]⟩

lemma packet_W {h m t x : ℕ} {v : Tiles} (hz : (h,v) ∈ packets m t)
    (hr : Reads (packetWord (h,v)) x) : W (beforeEnd (h,v)) x = v.length := by
  let w := leadingZeros h ++ tileWord v
  have hl : w.length = beforeEnd (h,v) := by
    simp [w,beforeEnd,(path_stats (mem_packets.mp hz).2).1]
  change bits (w++[true]).length x = w++[true] at hr
  rw [List.length_append,List.length_singleton] at hr
  have he := (right_end hr).1
  have ho := (path_stats (mem_packets.mp hz).2).2.1
  rw [W,← hl,he]
  simp [w,ho]

lemma W_split {z : Packet} {r : ℕ} (x : ℕ) (hr : beforeEnd z ≤ r) :
    W r x = W (beforeEnd z) x + ones (suffixBits r z x) := by
  have he : bits r x = bits (beforeEnd z) x ++ suffixBits r z x := by
    rw [suffixBits,← bits_add,Nat.add_sub_of_le hr]
  rw [W,he,ones_append] <;> rfl

lemma prefix_short {t x r : ℕ} {z : Packet} (hr : beforeEnd z ≤ r) (ht : r ≤ t)
    (hg : goodTail t (suffixBits t z x)) :
    (W r x:ℝ) ≤ W (beforeEnd z) x +
      ((r:ℝ) - beforeEnd z)/2 + 0.0001*(t:ℝ) := by
  have hlen : (suffixBits t z x).length = t-beforeEnd z := bits_length _ _
  have hd := hg (r-beforeEnd z) (by omega)
  have hp : (suffixBits t z x).take (r-beforeEnd z) = suffixBits r z x :=
    read_prefix (by omega : r-beforeEnd z ≤ t-beforeEnd z)
  rw [fairDev,hp,Nat.cast_sub hr] at hd
  rw [W_split x hr,Nat.cast_add]
  linarith

lemma cover_by_shortcut {j t x : ℕ} (hj : t ≤ j) (hh : j ≤ readTime t x) :
    ∃ r ≤ t, ordinaryOnes j x ≤ W r x ∧ readTime r x ≤ j+1 := by
  let u := stopped j x
  have hcut : u = cut (bits t x) j := by
    have he : bits j x = bits t x ++ bits (j-t) (T^[t] x) := by
      rw [← bits_add,Nat.add_sub_of_le hj]
    unfold u stopped
    rw [he,cut_tail _ _ _ hh]
  have hlen : u.length ≤ t := by
    rw [hcut]
    simpa using cut_length_le (bits t x) j
  have he : readTime u.length x = cost u := by
    rw [readTime,show bits u.length x = u from stopped_trace j x]
  have h₀ := (stopped_bounds j x).1
  have h₁ := (stopped_bounds j x).2.1
  exact ⟨u.length,hlen,N_at (by rw [he];exact h₀),he.le.trans h₁⟩

lemma prefix_size {t m h : ℕ} {v : Tiles} (hm : Narrow m t)
    (hz : (h,v) ∈ packets m t) (hk : 0.333*(t:ℝ) ≤ v.length) :
    beforeEnd (h,v) ≤ t ∧ (t:ℝ) ≤ (beforeEnd (h,v):ℝ)+v.length+1 := by
  obtain ⟨_,hl,hu⟩ := packet_cylinder_size hz hm.lt
  have h₀ : h+duration v = beforeEnd (h,v)+v.length := by
    simp [duration,beforeEnd,Nat.add_assoc]
  have h₁ : (m:ℝ) ≤ v.length := by
    have hc := hm.cap
    unfold zeta at hc
    linarith [(Nat.cast_nonneg t : 0 ≤ (t:ℝ))]
  have h₂ : m ≤ v.length := by exact_mod_cast h₁
  exact ⟨by omega, by exact_mod_cast (show t ≤ beforeEnd (h,v)+v.length+1 by omega)⟩

lemma first_band {t m h j x : ℕ} {v : Tiles}
    (ht : 10000 ≤ t) (hm : Narrow m t)
    (hz : (h,v) ∈ packets m t) (hr : Reads (packetWord (h,v)) x)
    (hl : 0.333*(t:ℝ) ≤ v.length) (hu : (v.length:ℝ) ≤ 0.385*t)
    (hg : goodTail t (suffixBits t (h,v) x))
    (hj : t ≤ j) (hend : 10*j ≤ 17*t) :
    gain j x ≤ -0.004*(t:ℝ)-1 := by
  have ht' : 10000 ≤ (t:ℝ) := by exact_mod_cast ht
  have hj' : (t:ℝ) ≤ j := by exact_mod_cast hj
  have hh : 10*(j:ℝ) ≤ 17*t := by exact_mod_cast hend
  have hw := packet_W hz hr
  obtain ⟨hb,hb'⟩ := prefix_size hm hz hl
  rcases le_total j (readTime t x) with h|h
  · obtain ⟨r,hrt,hn,hs⟩ := cover_by_shortcut hj h
    have hn' : (ordinaryOnes j x:ℝ) ≤ W r x := by exact_mod_cast hn
    rw [time_formula] at hs
    have hs' : (r:ℝ)+W r x ≤ (j:ℝ)+1 := by exact_mod_cast hs
    rcases le_total r (beforeEnd (h,v)) with he|he
    · have hw' : (W r x:ℝ) ≤ v.length := by exact_mod_cast (W_mono he x).trans_eq hw
      linarith [gain_ceiling j x]
    · have htail := prefix_short he hrt hg
      rw [hw] at htail
      have he' : (beforeEnd (h,v):ℝ) ≤ r := by exact_mod_cast he
      linarith [gain_ceiling j x]
  · have htail := prefix_short hb le_rfl hg
    rw [hw] at htail
    have hW : (W t x:ℝ) ≤ 0.578*t := by linarith
    linarith [(paper_eq_twenty_four h).2]

def longTailOK (t : ℕ) (z : Packet) (x : ℕ) : Prop :=
  (ones (suffixBits (extendedLength t) z x):ℝ) ≤
    0.52 * ((extendedLength t:ℝ) - beforeEnd z)

lemma second_band {t m h j x : ℕ} {v : Tiles}
    (ht : 10000 ≤ t) (hm : Narrow m t)
    (hz : (h,v) ∈ packets m t) (hr : Reads (packetWord (h,v)) x)
    (hl : 0.333*(t:ℝ) ≤ v.length) (hu : (v.length:ℝ) ≤ 0.385*t)
    (hover : longTailOK t (h,v) x)
    (hj : 17*t ≤ 10*j) (hend : j ≤ 2*t) :
    gain j x ≤ -0.004*(t:ℝ)-1 := by
  let M := extendedLength t
  have ht' : 10000 ≤ (t:ℝ) := by exact_mod_cast ht
  have hj' : 17*(t:ℝ) ≤ 10*j := by exact_mod_cast hj
  have hh : (j:ℝ) ≤ 2*t := by exact_mod_cast hend
  have hM₁ : 111*(t:ℝ) ≤ 100*(M:ℝ)+100 := by
    exact_mod_cast (show 111*t ≤ 100*M+100 by unfold M extendedLength; omega)
  have hM₂ : 100*(M:ℝ) ≤ 111*t := by
    exact_mod_cast (show 100*M ≤ 111*t by unfold M extendedLength; omega)
  obtain ⟨hb,hb'⟩ := prefix_size hm hz hl
  have hbM : beforeEnd (h,v) ≤ M := hb.trans (Nat.le_add_right _ _)
  have hW : (W M x:ℝ) ≤ 0.645*t := by
    rw [W_split x hbM,packet_W hz hr,Nat.cast_add]
    change (ones (suffixBits M (h,v) x):ℝ) ≤ 0.52*((M:ℝ) - beforeEnd (h,v)) at hover
    linarith
  rcases le_total j (readTime M x) with h|h
  · have hN : (ordinaryOnes j x:ℝ) ≤ W M x := by exact_mod_cast N_at h
    linarith [gain_ceiling j x]
  · linarith [(paper_eq_twenty_four h).2]

/-! ## Transfer the estimates to simultaneous descent

The only hypothesis that is not discharged below for the endpoint 2L is
the estimate for the overrun bits. Its proposition quantifies over all
narrow caps and all translated intervals. No such hypothesis is used at 1.7L.
-/

def overrunBad (a X m : ℕ) : Finset ℕ :=
  let t := horizon X
  (waitingSet a X t (m+1)).filter fun x =>
    Typical m X t x ∧ ∃ z ∈ packets m t, Reads (packetWord z) x ∧ ¬ longTailOK t z x

/-- Equation (25), spelled out as a proposition, not asserted as a theorem.
    The sublinear loss is expressed by a bound for every positive ε. -/
def OverrunEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ a m : ℕ, 0 < a → 3 ≤ m →
    Narrow m (horizon X) →
      ((overrunBad a X m).card:ℝ) ≤
        baseSize X (horizon X) m * two ((-0.0002 + ε)*(horizon X:ℝ))

def overrunCharge (d a X m : ℕ) : Finset ℕ :=
  if d=17 then ∅ else overrunBad a X m

def breaksBand (d X x : ℕ) : Prop :=
  ∃ j : ℕ, horizon X ≤ j ∧ 10*j ≤ d*horizon X ∧
    (x:ℝ)*(X:ℝ)^(-(1/250:ℝ)) < ((C^[j] x:ℕ):ℝ)

def bandExceptions (d a X k : ℕ) : Finset ℕ :=
  (waitingSet a X (horizon X) k).filter (breaksBand d X)

lemma band_cover {d a X m : ℕ} (hd : d ≤ 20) (ht : 10000 ≤ horizon X)
    (hm : Narrow m (horizon X)) (hm' : 3 ≤ m)
    (ha : (horizon X:ℝ)+1 ≤ two (0.1*(horizon X:ℝ))) :
    bandExceptions d a X (m+1) ⊆
      (atypical a X (horizon X) m ∪ shortBad a X m (horizon X)) ∪ overrunCharge d a X m := by
  intro x hx
  obtain ⟨hw,j,hj,hend,hbad⟩ := Finset.mem_filter.mp hx
  by_cases htyp : Typical m X (horizon X) x
  · have hkeep := htyp
    obtain ⟨hsize,h,v,hz,hr,_,hc⟩ := htyp
    obtain ⟨hl,hu⟩ := K_down hm' hc
    have hj2 : j ≤ 2*horizon X := by
      have hh := Nat.mul_le_mul_right (horizon X) hd
      omega
    have hn : ¬ gain j x ≤ -0.004*(horizon X:ℝ)-1 := fun hg =>
      (not_lt_of_ge (drop_from_gain ht rfl hj2 hsize ha hg)) hbad
    rcases le_total (10*j) (17*horizon X) with hstop|hstop
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      have hh : ¬ goodTail (horizon X) (suffixBits (horizon X) (h,v) x) :=
        fun hg => hn (first_band ht hm hz hr hl hu hg hj hstop)
      exact Finset.mem_biUnion.mpr ⟨(h,v),hz,Finset.mem_filter.mpr
        ⟨mem_packetStarts.mpr ⟨(Finset.mem_filter.mp hw).1,hr⟩,hh⟩⟩
    · by_cases he : d=17
      · rw [he] at hend
        by_cases hg : goodTail (horizon X) (suffixBits (horizon X) (h,v) x)
        · exact False.elim (hn (first_band ht hm hz hr hl hu hg hj hend))
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨(h,v),hz,Finset.mem_filter.mpr
            ⟨mem_packetStarts.mpr ⟨(Finset.mem_filter.mp hw).1,hr⟩,hg⟩⟩))
      · have hh : ¬ longTailOK (horizon X) (h,v) x :=
          fun hg => hn (second_band ht hm hz hr hl hu hg hstop hj2)
        apply Finset.mem_union_right
        rw [overrunCharge,if_neg he]
        exact Finset.mem_filter.mpr ⟨hw,hkeep,(h,v),hz,hr,hh⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,htyp⟩))

lemma charge_bound (d : ℕ) (hc : d=17 ∨ OverrunEstimate) :
    ∀ᶠ X : ℕ in atTop, ∀ a m : ℕ, 0 < a → 3 ≤ m → Narrow m (horizon X) →
      ((overrunCharge d a X m).card:ℝ) ≤
        8*(X:ℝ)^(-earlyExponent)*B a X (horizon X) (m+1) := by
  by_cases he : d=17
  · filter_upwards [eventually_ge_atTop 1] with X hX
    intro a m _ _ _
    simp only [overrunCharge,if_pos he,Finset.card_empty,Nat.cast_zero]
    positivity
  have ho := hc.resolve_left he
  filter_upwards [ho 0.0001 (by norm_num), early_B,eventually_ge_atTop 1] with X hu hb hX
  intro a m ha hm' hm
  have hp : 0 < baseSize X (horizon X) m := base_pos hX
  have hl := (hb a m hm).1
  have hη : earlyExponent ≤ 0.0001 := by
    have h₁ : markovRate zeta ≤ 1/10 := min_le_left _ _
    have h₂ : earlyExponent ≤ tailRate zeta/4 := min_le_right _ _
    change earlyExponent ≤ (markovRate zeta * (1/1000000)/2)/4 at h₂
    linarith
  have h₃ := two_to_X (X:=X) (Nat.zero_lt_of_lt hm.lt) rfl earlyExponent_pos
  have h₄ : two ((-0.0002+0.0001)*(horizon X:ℝ)) ≤ (X:ℝ)^(-earlyExponent) :=
    (two_mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))).trans h₃
  rw [overrunCharge, if_neg he]
  refine (hu a m ha hm' hm).trans ?_
  have h₅ := mul_le_mul_of_nonneg_left h₄ hp.le
  have h₆ := mul_le_mul_of_nonneg_left hl (show 0 ≤ (X:ℝ)^(-earlyExponent) by positivity)
  linarith

lemma narrow_band (d : ℕ) (hd : d ≤ 20) (hc : d=17 ∨ OverrunEstimate) :
    ∀ᶠ X : ℕ in atTop, ∀ a m : ℕ, 0 < a → 3 ≤ m → Narrow m (horizon X) →
      0 < B a X (horizon X) (m+1) ∧
      ((bandExceptions d a X (m+1)).card:ℝ) ≤
        216*(X:ℝ)^(-earlyExponent)*B a X (horizon X) (m+1) := by
  filter_upwards [paper_lemma_four,paper_eq_twenty_three,charge_bound d hc,
    eventually_large 10000,eventually_ge_atTop 1,
    horizon_atTop.eventually (absorb_linear (show (0:ℝ) < 0.1 by norm_num))]
    with X h₁ h₂ h₃ ht hX hA
  intro a m ha hm' hm
  obtain ⟨hB,_,hb⟩ := h₁ a m hm
  have hu := h₂ a m hm
  have hv := h₃ a m ha hm' hm
  have hS := Finset.card_le_card (band_cover (a:=a) hd ht hm hm' hA)
  have hN := hS.trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hR : ((bandExceptions d a X (m+1)).card:ℝ) ≤
      ((atypical a X (horizon X) m).card:ℝ) + ((shortBad a X m (horizon X)).card:ℝ) +
      ((overrunCharge d a X m).card:ℝ) := by exact_mod_cast hN
  exact ⟨waiting_positive hX hB,by linarith⟩

lemma band_mono_extra (d a X : ℕ) {k k' : ℕ} (_h : k ≤ k') :
    ((bandExceptions d a X k').card:ℝ) ≤ (bandExceptions d a X k).card +
      ((X:ℝ) - B a X (horizon X) k) := by
  let I := interval a X
  let S := waitingSet a X (horizon X) k
  have hi : S ⊆ I := Finset.filter_subset _ _
  have he : bandExceptions d a X k' ⊆ bandExceptions d a X k ∪ (I \ S) := by
    intro x hx
    obtain ⟨hw,hx⟩ := Finset.mem_filter.mp hx
    rcases em (x ∈ S) with hs|hs
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,hx⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1,hs⟩)
  have hb := (Finset.card_le_card he).trans (Finset.card_union_le _ _)
  have hc := Finset.card_sdiff_add_card_eq_card hi
  have hd : I.card = X := card_interval _ _
  have hg : (bandExceptions d a X k').card + S.card ≤ (bandExceptions d a X k).card + X := by
    omega
  have hg' : ((bandExceptions d a X k').card:ℝ)+(S.card:ℝ) ≤
      ((bandExceptions d a X k).card:ℝ)+X := by exact_mod_cast hg
  change ((bandExceptions d a X k').card:ℝ) ≤ ((bandExceptions d a X k).card:ℝ)+
    ((X:ℝ)-(S.card:ℝ))
  linarith

def BandStatement (d : ℕ) : Prop :=
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop, ∀ a k : ℕ, 0 < a → 4 ≤ k →
      0 < B a X (horizon X) k ∧ ((bandExceptions d a X k).card:ℝ)/B a X (horizon X) k ≤
        232*(X:ℝ)^(-η)

lemma extend_band (d : ℕ) (hd : d ≤ 20) (hc : d=17 ∨ OverrunEstimate) : BandStatement d := by
  unfold BandStatement
  refine ⟨earlyExponent,earlyExponent_pos,?_⟩
  filter_upwards [narrow_band d hd hc, truncate_complement, eventually_large 3000000,
    eventually_ge_atTop 1] with X hdown hc ht hX
  intro a k ha' hk
  let t := horizon X
  let m := min (k-1) (truncate t)
  have htr := truncate_bounds ht
  have hm' : 3 ≤ m := le_min (by omega) htr.1
  have hmk : m+1 ≤ k := by dsimp [m]; omega
  have hm : Narrow m t := ⟨by omega,(Nat.mul_le_mul_left _ (min_le_right _ _)).trans htr.2.2⟩
  obtain ⟨hp,hb⟩ := hdown a m ha' hm' hm
  have hmono : B a X t (m+1) ≤ B a X t k :=
    Finset.card_le_card (waiting_subset a X t hmk)
  have hkpos : 0 < B a X t k := hp.trans_le hmono
  have hX' : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hpow : 0 ≤ (X:ℝ)^(-earlyExponent) := by positivity
  have hreal : (B a X t (m+1):ℝ) ≤ B a X t k := by exact_mod_cast hmono
  have hsmall : ((bandExceptions d a X (m+1)).card:ℝ) ≤
      216*(X:ℝ)^(-earlyExponent)*B a X t k :=
    hb.trans (mul_le_mul_of_nonneg_left hreal (by positivity))
  have hbig : ((bandExceptions d a X k).card:ℝ) ≤
      232*(X:ℝ)^(-earlyExponent)*B a X t k := by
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
    have ha := band_mono_extra d a X hmk
    change ((bandExceptions d a X k).card:ℝ) ≤ ((bandExceptions d a X (m+1)).card:ℝ) +
      ((X:ℝ)-B a X t (m+1)) at ha
    linarith [hcov.1]
  exact ⟨hkpos,(div_le_iff₀ (by exact_mod_cast hkpos)).mpr hbig⟩

/-- Uniform descent for L ≤ j ≤ 17L/10 without a hypothesis about the extra bits. -/
theorem band_to_seventeen_tenths : BandStatement 17 :=
  extend_band 17 (by decide) (Or.inl rfl)

/-- Theorem 2(b) conditional on (25). This declaration explicitly requires
    its proof as an argument. The input is not available in this file. -/
theorem band_from_overrun (h25 : OverrunEstimate) : BandStatement 20 :=
  extend_band 20 le_rfl (Or.inr h25)

end Hailstone
end
