import Hailstone

/-!
# Frequency of odd triggers, §1.1, equation (5)

Uncompiled Lean 4 / mathlib v4.24.0 proof draft.  Import Hailstone.lean first.
We only expose t bits, the longest finite prefix touched by the estimates.
The deterministic comparison length is rounded down to a multiple of k.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

def Trigger (k x : ℕ) : Prop := bit x = true ∧ 2^k ∣ C x

def flag (P : Prop) : ℝ := if P then 1 else 0

lemma flag_bounds (P : Prop) : 0 ≤ flag P ∧ flag P ≤ 1 := by
  unfold flag
  split <;> norm_num

/-- Count over ordinary input times 0 ≤ j < t. -/
def J (k t x : ℕ) : ℝ :=
  ∑ j ∈ Finset.range t, flag (Trigger k (C^[j] x))

theorem J_card (k t x : ℕ) :
    J k t x = (((Finset.range t).filter fun j => Trigger k (C^[j] x)).card:ℝ) := by
  have e : (∑ _j ∈ (Finset.range t).filter (fun j => Trigger k (C^[j] x)), (1:ℝ)) =
      (((Finset.range t).filter fun j => Trigger k (C^[j] x)).card:ℝ) := by simp
  rw [← e, Finset.sum_filter] <;> rfl

lemma even_run_iff (x r : ℕ) :
    bits r x = List.replicate r false ↔ 2^r ∣ x := by
  refine ⟨even_run, ?_⟩
  induction r generalizing x with
  | zero => intro _; rfl
  | succ r ih =>
    intro hd
    rw [pow_succ'] at hd
    have h2 : 2 ∣ x := dvd_trans (dvd_mul_right _ _) hd
    have hb : bit x = false := by simp [bit, Nat.mod_eq_zero_of_dvd h2]
    have hd' : 2^r ∣ T x := by
      apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < (2:ℕ))).mp
      rw [(when_zero hb).2.1]
      exact hd
    rw [bits, List.replicate_succ, hb, ih _ hd']

lemma trigger_iff {k : ℕ} (hk : 0 < k) (x : ℕ) :
    Trigger k x ↔ bits k x = needle k := by
  cases k with
  | zero => omega
  | succ r =>
    simp only [Trigger, needle, Nat.add_sub_cancel, bits, List.cons.injEq,
      even_run_iff, pow_succ']
    constructor
    · rintro ⟨hb,hd⟩
      refine ⟨hb, ?_⟩
      rw [(when_one hb).2.2, ← (when_one hb).2.1] at hd
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < (2:ℕ))).mp hd
    · rintro ⟨hb,hd⟩
      refine ⟨hb, ?_⟩
      rw [(when_one hb).2.2, ← (when_one hb).2.1]
      exact mul_dvd_mul_left 2 hd

lemma J_add (k t u x : ℕ) :
    J k (t+u) x = J k t x + J k u (C^[t] x) := by
  unfold J
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Nat.add_comm t i, Function.iterate_add_apply]

lemma J_tick (k x : ℕ) : J k (ticks (bit x)) x = flag (Trigger k x) := by
  cases hb : bit x with
  | false => simp [ticks,J]
  | true =>
    have he : bit (C x) = false := by
      have hx := (when_one hb).1
      have hm : (3*x+1)%2=0 := by omega
      rw [(when_one hb).2.2]
      simp [bit,hm]
    have hn : ¬ Trigger k (C x) := by simp [Trigger,he]
    have hz : flag (Trigger k (C x)) = 0 := if_neg hn
    change J k 2 x = _
    rw [J,Finset.sum_range_succ,Finset.sum_range_one]
    change flag (Trigger k x) + flag (Trigger k (C x)) = _
    rw [hz,add_zero]

lemma J_clock (k n x : ℕ) :
    J k (cost (bits n x)) x = ∑ i ∈ Finset.range n, flag (Trigger k (T^[i] x)) := by
  induction n generalizing x with
  | zero => simp [J,bits]
  | succ n ih =>
    rw [bits,cost_cons,Nat.add_comm (cost _),J_add,J_tick,clocks,ih,
      Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    exact add_comm _ _

def obs (k : ℕ) (w : Word) (i : ℕ) : ℝ :=
  flag ((w.drop i).take k = needle k)

def windows (k r : ℕ) (w : Word) : ℝ := ∑ i ∈ Finset.range r, obs k w i

lemma prefix_window {n i k x : ℕ} (hi : i+k ≤ n) :
    ((bits n x).drop i).take k = bits k (T^[i] x) := by
  have h : bits n x = bits i x ++ bits (n-i) (T^[i] x) := by
    rw [← bits_add, show i+(n-i) = n by omega]
  rw [h, List.drop_left' (bits_length i x), read_prefix (by omega)]

lemma windows_one (r : ℕ) (w : Word) (hr : r ≤ w.length) :
    windows 1 r w = (ones (w.take r):ℝ) := by
  induction r generalizing w with
  | zero => simp [windows]
  | succ r ih =>
    cases w with
    | nil => simp at hr
    | cons b w =>
      have h : r ≤ w.length := by simpa using hr
      have hh := ih w h
      unfold windows at hh ⊢
      rw [Finset.sum_range_succ']
      have hw : ∀ i : ℕ, obs 1 (b::w) (i+1) = obs 1 w i := by
        intro i
        simp only [obs, List.drop_succ_cons]
      simp only [hw,hh,List.take_succ_cons]
      cases b <;> simp [obs,flag,needle]

lemma segment_bounds (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (m n : ℕ) (hm : m ≤ n) :
    (∑ i ∈ Finset.range m, f i) ≤ ∑ i ∈ Finset.range n, f i ∧
    (∑ i ∈ Finset.range n, f i) ≤ (∑ i ∈ Finset.range m, f i) + ((n:ℝ)-m) := by
  have e : (∑ i ∈ Finset.range n, f i) =
      (∑ i ∈ Finset.range m, f i) + ∑ i ∈ Finset.range (n-m), f (m+i) := by
    rw [← Finset.sum_range_add, Nat.add_sub_of_le hm]
  have hl : 0 ≤ ∑ i ∈ Finset.range (n-m), f (m+i) :=
    Finset.sum_nonneg fun i _ => (hf _).1
  have hu : (∑ i ∈ Finset.range (n-m), f (m+i)) ≤ (n:ℝ)-m := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (n-m), (1:ℝ) := Finset.sum_le_sum fun i _ => (hf _).2
      _ = _ := by simp [Nat.cast_sub hm]
  exact ⟨by linarith,by linarith⟩

lemma segment_lipschitz (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (m n : ℕ) :
    |(∑ i ∈ Finset.range m, f i) - ∑ i ∈ Finset.range n, f i| ≤ |(m:ℝ)-n| := by
  rcases le_total m n with h|h
  · obtain ⟨h₁,h₂⟩ := segment_bounds f hf m n h
    exact abs_le.mpr ⟨by linarith [neg_le_abs ((m:ℝ)-n)],by linarith [abs_nonneg ((m:ℝ)-n)]⟩
  · obtain ⟨h₁,h₂⟩ := segment_bounds f hf n m h
    exact abs_le.mpr ⟨by linarith [abs_nonneg ((m:ℝ)-n)],by linarith [le_abs_self ((m:ℝ)-n)]⟩

/-! ## End effects and the stopping time

If a t-bit word extends the stopped code of x, all but at most k
of the windows at its first n positions are fully determined. -/

lemma stop_take {w : Word} {t x : ℕ} (he : cut w t = stopped t x) :
    w.take (stopped t x).length = stopped t x := by
  obtain ⟨v,hv⟩ := cut_prefix w t
  rw [he] at hv
  rw [hv, List.take_left]

lemma clock_window_error {w : Word} {t x k : ℕ} (hk : 0 < k)
    (he : cut w t = stopped t x) :
    |J k t x - windows k (stopped t x).length w| ≤ (k:ℝ)+1 := by
  let n := (stopped t x).length
  let s := cost (stopped t x)
  let f : ℕ → ℝ := fun i => flag (Trigger k (T^[i] x))
  have hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1 := fun _ => flag_bounds _
  have hg : ∀ i, 0 ≤ obs k w i ∧ obs k w i ≤ 1 := fun _ => flag_bounds _
  have heq : (∑ i ∈ Finset.range (n-k), f i) = windows k (n-k) w := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hle : i+k ≤ n := by have := Finset.mem_range.mp hi; omega
    have hpre : w.take n = bits n x := (stop_take he).trans (stopped_trace t x).symm
    have hbit : (w.drop i).take k = bits k (T^[i] x) := by
      rw [← prefix_window (x:=x) hle, ← hpre, List.drop_take, List.take_take,
        Nat.min_eq_left (by omega : k ≤ n-i)]
    unfold f obs
    rw [hbit, trigger_iff hk]
  have hf' : J k s x = ∑ i ∈ Finset.range n, f i := by
    have hj := J_clock k n x
    rw [show bits n x = stopped t x from stopped_trace t x] at hj
    exact hj
  have hk' : (n:ℝ) - ((n-k:ℕ):ℝ) ≤ k := by
    have h : (n:ℝ) ≤ ((n-k:ℕ):ℝ) + k := by exact_mod_cast (show n ≤ n-k+k by omega)
    linarith
  obtain ⟨h₁,h₂⟩ := segment_bounds f hf (n-k) n (Nat.sub_le _ _)
  obtain ⟨h₃,h₄⟩ := segment_bounds (obs k w) hg (n-k) n (Nat.sub_le _ _)
  have hh : t ≤ s ∧ s ≤ t+1 := ⟨(stopped_bounds t x).1,(stopped_bounds t x).2.1⟩
  have hs : (s:ℝ) ≤ (t:ℝ)+1 := by exact_mod_cast hh.2
  obtain ⟨ht₁, ht₂⟩ := segment_bounds
    (fun j => flag (Trigger k (C^[j] x))) (fun _ => flag_bounds _) t s hh.1
  change J k t x ≤ J k s x at ht₁
  change J k s x ≤ J k t x + ((s:ℝ)-t) at ht₂
  change |J k t x - windows k n w| ≤ _
  unfold windows at heq ⊢
  apply abs_le.mpr
  constructor <;> linarith

lemma cost_increment (w : Word) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length) :
    (j:ℝ) - i ≤ (cost (w.take j):ℝ) - cost (w.take i) := by
  have h : cost (w.take j) = cost (w.take i) + cost ((w.drop i).take (j-i)) := by
    rw [← cost_append, ← List.take_add, Nat.add_sub_of_le hij]
  have hlen : ((w.drop i).take (j-i)).length = j-i := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have hl := (cost_bounds ((w.drop i).take (j-i))).1
  rw [hlen] at hl
  have hu : (j:ℝ) + (cost (w.take i):ℝ) ≤ (cost (w.take j):ℝ) + i := by
    exact_mod_cast (show j + cost (w.take i) ≤ cost (w.take j) + i by omega)
  linarith

lemma length_control {t x r : ℕ} {w : Word} (hw : w.length=t)
    (he : cut w t = stopped t x) (hr : r ≤ t) :
    |((stopped t x).length:ℝ) - r| ≤ |(cost (w.take r):ℝ) - t| + 1 := by
  let n := (stopped t x).length
  have hn : n ≤ w.length := by rw [hw]; exact (stopped_bounds t x).2.2.1
  have hc : w.take n = stopped t x := stop_take he
  have ht : (t:ℝ) ≤ cost (stopped t x) := by exact_mod_cast (stopped_bounds t x).1
  have hu : (cost (stopped t x):ℝ) ≤ (t:ℝ)+1 := by exact_mod_cast (stopped_bounds t x).2.1
  change |(n:ℝ) - r| ≤ _
  rcases le_total r n with h|h
  · have hi := cost_increment w h hn
    rw [hc] at hi
    have h' : (r:ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_nonneg (sub_nonneg.mpr h')]
    linarith [neg_le_abs ((cost (w.take r):ℝ)-t)]
  · have hi := cost_increment w h (hr.trans_eq hw.symm)
    rw [hc] at hi
    have h' : (n:ℝ) ≤ r := by exact_mod_cast h
    rw [abs_of_nonpos (sub_nonpos.mpr h')]
    linarith [le_abs_self ((cost (w.take r):ℝ)-t)]

/-- The canonical frequency per ordinary step, not per shortcut. -/
def rate (k : ℕ) : ℝ := q^(k-1)/(1+theta)

lemma rate_formula (k : ℕ) : rate k = hitWeight k / (1+p) := by
  have hθ : 0 < 1+theta := by linarith [theta_pos]
  have hp : 0 < 1+p := by linarith [p_pos]
  rw [rate, hitWeight, div_eq_div_iff hθ.ne' hp.ne']
  linarith [congrArg (fun a : ℝ => q^(k-1)*a) ptheta]

/-- Take the largest multiple of k not exceeding t/(1+p). -/
def classSize (k t : ℕ) : ℕ := ⌊(t:ℝ) / ((1+p)*k)⌋₊
def referenceLength (k t : ℕ) : ℕ := classSize k t * k

lemma reference_bounds {k t : ℕ} (hk : 0 < k) :
    (1+p) * (referenceLength k t:ℝ) ≤ t ∧
    (t:ℝ) < (1+p) * (referenceLength k t:ℝ) + 2*k ∧
    referenceLength k t ≤ t := by
  have hp := p_pos
  have hd : 0 < (1+p)*(k:ℝ) := by positivity
  have hl : (classSize k t:ℝ) ≤ (t:ℝ)/((1+p)*k) := Nat.floor_le (by positivity)
  have hu : (t:ℝ)/((1+p)*k) < (classSize k t:ℝ)+1 := Nat.lt_floor_add_one _
  have h₁ : (1+p)*(referenceLength k t:ℝ) ≤ t := by
    rw [referenceLength, Nat.cast_mul]
    linarith [(le_div_iff₀ hd).mp hl]
  have h₂ : (t:ℝ) < (1+p)*(referenceLength k t:ℝ)+2*k := by
    rw [referenceLength, Nat.cast_mul]
    linarith [(div_lt_iff₀ hd).mp hu,
      mul_le_mul_of_nonneg_right p_bounds.2.le (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
  refine ⟨h₁,h₂,?_⟩
  have h₃ : (referenceLength k t:ℝ) ≤ t := by
    linarith [mul_nonneg hp.le (Nat.cast_nonneg (referenceLength k t) : 0 ≤ (referenceLength k t:ℝ))]
  exact_mod_cast h₃

lemma reference_room {k t : ℕ} (hk : 0 < k) (ht : 3*k ≤ t) :
    referenceLength k t + k ≤ t := by
  have h₁ := (reference_bounds (t:=t) hk).1
  have h₂ : 3*(k:ℝ) ≤ t := by exact_mod_cast ht
  have hl := mul_le_mul_of_nonneg_right p_bounds.1.le
    (Nat.cast_nonneg (referenceLength k t) : 0 ≤ (referenceLength k t:ℝ))
  have h : (referenceLength k t:ℝ)+k ≤ t := by linarith
  exact_mod_cast h

/-! ## Disjoint classes of starting positions modulo k -/

/-- Centred number of the m disjoint k-bit trials in w. -/
def fluct (k m : ℕ) (w : Word) : ℝ :=
  ∑ j ∈ Finset.range m, (obs k w (j*k) - hitWeight k)

lemma fluct_one (r : ℕ) (w : Word) (hr : r ≤ w.length) :
    fluct 1 r w = (ones (w.take r):ℝ) - r*p := by
  rw [← windows_one r w hr]
  simp [fluct, windows, hitWeight, Finset.sum_sub_distrib]

lemma fluct_tail (k m : ℕ) (w : Word) :
    fluct k (m+1) w = fluct k m (w.drop k) + (obs k w 0 - hitWeight k) := by
  unfold fluct
  rw [Finset.sum_range_succ']
  simp only [zero_mul]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [obs, obs, List.drop_drop, Nat.succ_mul, Nat.add_comm (j*k) k]

lemma class_decomposition (k m : ℕ) (w : Word) :
    windows k (m*k) w - ((m*k:ℕ):ℝ) * hitWeight k =
      ∑ i ∈ Finset.range k, fluct k m (w.drop i) := by
  induction m with
  | zero => simp [windows,fluct]
  | succ m ih =>
    have hu : windows k ((m+1)*k) w =
        windows k (m*k) w + ∑ i ∈ Finset.range k, obs k (w.drop i) (m*k) := by
      rw [Nat.succ_mul, windows, Finset.sum_range_add, windows]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [obs, obs, List.drop_drop, Nat.add_comm (m*k) i]
    have hc : (∑ i ∈ Finset.range k, fluct k (m+1) (w.drop i)) =
        (∑ i ∈ Finset.range k, fluct k m (w.drop i)) +
        ((∑ i ∈ Finset.range k, obs k (w.drop i) (m*k)) - (k:ℝ)*hitWeight k) := by
      have hstep (v : Word) : fluct k (m+1) v =
          fluct k m v + (obs k v (m*k) - hitWeight k) := by
        unfold fluct
        rw [Finset.sum_range_succ]
      simp only [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hu,hc,← ih, Nat.succ_mul, Nat.cast_add]
    ring

lemma class_bound {k m : ℕ} {w : Word} {e : ℝ}
    (h : ∀ i < k, |fluct k m (w.drop i)| ≤ e) :
    |windows k (m*k) w - ((m*k:ℕ):ℝ)*hitWeight k| ≤ (k:ℝ)*e := by
  rw [class_decomposition]
  calc
    _ ≤ ∑ i ∈ Finset.range k, |fluct k m (w.drop i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range k, e := Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)
    _ = _ := by simp

lemma rate_rounding {k t : ℕ} (hk : 0 < k) :
    |(referenceLength k t:ℝ)*hitWeight k - (t:ℝ)*rate k| ≤ 2*k := by
  let r : ℝ := referenceLength k t
  let h := hitWeight k
  have hp := p_pos
  have h₀ : 0 ≤ h/(1+p) := div_nonneg (hitWeight_pos k).le (by positivity)
  have h₁ : h/(1+p) ≤ 1 := (div_le_one (by positivity)).mpr (by
    dsimp only [h]; linarith [hitWeight_lt_one k])
  obtain ⟨hl,hu,_⟩ := reference_bounds (t:=t) hk
  have he : r*h - t*rate k = -(((t:ℝ) - (1+p)*r) * (h/(1+p))) := by
    rw [rate_formula]
    dsimp only [h]
    field_simp <;> ring
  change |r*h - t*rate k| ≤ _
  have hn : 0 ≤ (t:ℝ)-(1+p)*r := sub_nonneg.mpr hl
  rw [he, abs_neg, abs_of_nonneg (mul_nonneg hn h₀)]
  exact (mul_le_of_le_one_right hn h₁).trans (by dsimp only [r]; linarith)

/-- Chain the two deviations and the boundary losses.  The tolerance e
    is an absolute count, later chosen as a small multiple of t. -/
lemma trigger_comparison {t k x : ℕ} {w : Word} {e : ℝ}
    (hk : 0 < k) (hw : w.length = t) (he : cut w t = stopped t x)
    (ho : |fluct 1 (referenceLength k t) w| ≤ e)
    (hc : ∀ i < k, |fluct k (classSize k t) (w.drop i)| ≤ e) :
    |J k t x - (t:ℝ)*rate k| ≤ ((k:ℝ)+1)*e + 5*k + 2 := by
  let r := referenceLength k t
  let n := (stopped t x).length
  obtain ⟨hl,hu,hr⟩ := reference_bounds (t:=t) hk
  have hr' : r ≤ w.length := hr.trans_eq hw.symm
  have hcost : |(cost (w.take r):ℝ) - t| ≤ e + 2*k := by
    change |fluct 1 r w| ≤ e at ho
    rw [fluct_one r w hr'] at ho
    rw [cost,List.length_take,Nat.min_eq_left hr',Nat.cast_add]
    change (1+p)*(r:ℝ) ≤ t at hl
    change (t:ℝ) < (1+p)*(r:ℝ)+2*k at hu
    obtain ⟨h₁,h₂⟩ := abs_le.mp ho
    apply abs_le.mpr
    constructor <;> linarith [(Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
  have hlen : |(n:ℝ)-r| ≤ e+2*k+1 :=
    (length_control hw he hr).trans (add_le_add hcost le_rfl)
  have hwin : |windows k n w - windows k r w| ≤ e+2*k+1 :=
    (segment_lipschitz (obs k w) (fun _ => flag_bounds _) n r).trans hlen
  have hj : |J k t x - windows k n w| ≤ (k:ℝ)+1 := clock_window_error hk he
  have hm : |windows k r w - (r:ℝ)*hitWeight k| ≤ (k:ℝ)*e := class_bound hc
  have hf : |(r:ℝ)*hitWeight k - (t:ℝ)*rate k| ≤ 2*k := rate_rounding hk
  obtain ⟨hj₁,hj₂⟩ := abs_le.mp hj
  obtain ⟨hw₁,hw₂⟩ := abs_le.mp hwin
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
  obtain ⟨hf₁,hf₂⟩ := abs_le.mp hf
  apply abs_le.mpr
  constructor <;> linarith

/-! ## A finite binomial tail bound

The two expressions to control are a one-count (k = 1) and the
numbers of occurrences inside the k residue classes.  The same
exponential estimate applies to every class. -/

lemma small_exp {s y : ℝ} (hs : |s| ≤ 1) (hy : |y| ≤ 1) :
    Real.exp (s*y) ≤ 1 + s^2 + s*y := by
  have h : |s*y| ≤ |s| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hy
  have hu := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (h.trans hs))
  linarith [sq_le_sq.mpr h]

lemma trial_mean {k : ℕ} (hk : 0 < k) :
    (∑ u ∈ words k, mass u * flag (u = needle k)) = hitWeight k := by
  rw [Finset.sum_eq_single_of_mem (needle k) (mem_words.mpr (needle_len hk))]
  · simp [flag,mass_needle]
  · intro u _ hu
    simp [flag,hu]

lemma trial_mgf {k : ℕ} {s : ℝ} (hk : 0 < k) (hs : |s| ≤ 1) :
    (∑ u ∈ words k, mass u * Real.exp (s*(flag (u=needle k) - hitWeight k))) ≤
      Real.exp (s^2) := by
  let Y : Word → ℝ := fun u => flag (u=needle k) - hitWeight k
  have hy (u : Word) : |Y u| ≤ 1 := by
    obtain ⟨hl,hu⟩ := flag_bounds (u=needle k)
    unfold Y
    apply abs_le.mpr
    constructor <;> linarith [hitWeight_lt_one k,hitWeight_pos k]
  have h0 : (∑ u ∈ words k, mass u * Y u) = 0 := by
    simp only [Y, mul_sub, Finset.sum_sub_distrib, trial_mean hk, ← Finset.sum_mul,
      sum_mass_words, one_mul, sub_self]
  calc
    _ ≤ ∑ u ∈ words k, (mass u * (1+s^2) + s*(mass u*Y u)) := by
      refine Finset.sum_le_sum ?_
      intro u _
      exact (mul_le_mul_of_nonneg_left (small_exp hs (hy u)) (mass_pos u).le).trans_eq
        (by ring)
    _ = 1+s^2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h0, sum_mass_words]
      ring
    _ ≤ _ := by linarith [Real.add_one_le_exp (s^2)]

lemma fluct_split {k : ℕ} (m n : ℕ) (s : ℝ) :
    (∑ w ∈ words (k+n), mass w * Real.exp (s*fluct k (m+1) w)) =
    (∑ u ∈ words k, mass u * Real.exp (s*(flag (u=needle k)-hitWeight k))) *
    (∑ v ∈ words n, mass v * Real.exp (s*fluct k m v)) := by
  rw [sum_words_split, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro u hu
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro v _
  have h := mem_words.mp hu
  have he : obs k (u++v) 0 = flag (u = needle k) := by
    rw [obs, List.drop_zero, List.take_left' h]
  rw [mass_append, fluct_tail, List.drop_left' h, he, mul_add, Real.exp_add]
  ring

lemma fluct_mgf {k m n : ℕ} {s : ℝ} (hk : 0 < k) (hs : |s| ≤ 1)
    (hlen : m*k ≤ n) :
    (∑ w ∈ words n, mass w * Real.exp (s*fluct k m w)) ≤
      Real.exp ((m:ℝ)*s^2) := by
  induction m generalizing n with
  | zero => simp [fluct, sum_mass_words]
  | succ m ih =>
    rw [Nat.succ_mul] at hlen
    have en : n = k+(n-k) := by omega
    have hb := ih (n:=n-k) (by omega)
    rw [en,fluct_split, Nat.cast_succ,add_mul,one_mul,Real.exp_add,mul_comm
      (Real.exp ((m:ℝ)*s^2))]
    have hpos : 0 ≤ ∑ w ∈ words (n-k), mass w * Real.exp (s*fluct k m w) :=
      Finset.sum_nonneg fun w _ => mul_nonneg (mass_pos w).le (Real.exp_nonneg _)
    exact mul_le_mul (trial_mgf hk hs) hb hpos (Real.exp_nonneg _)

lemma shifted_mean {t i : ℕ} (hi : i ≤ t) (f : Word → ℝ) :
    (∑ w ∈ words t, mass w * f (w.drop i)) =
      ∑ v ∈ words (t-i), mass v * f v := by
  have ht : words t = words (i+(t-i)) := by rw [Nat.add_sub_of_le hi]
  rw [ht, sum_words_split]
  calc
    _ = ∑ u ∈ words i, mass u * (∑ v ∈ words (t-i), mass v * f v) := by
      refine Finset.sum_congr rfl ?_
      intro u hu
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro v _
      rw [mass_append, List.drop_left' (mem_words.mp hu), mul_assoc]
    _ = _ := by rw [← Finset.sum_mul, sum_mass_words, one_mul]

/-- The contribution on one side of the Chernoff bound. -/
lemma signed_tail {t i k m : ℕ} {s a : ℝ}
    (hk : 0 < k) (hs : |s| ≤ 1) (hlen : i+m*k ≤ t) :
    (∑ w ∈ words t, mass w * Real.exp (s*fluct k m (w.drop i) - a)) ≤
      Real.exp ((t:ℝ)*s^2-a) := by
  have hi : i ≤ t := by omega
  have hm : m ≤ t :=
    (Nat.le_mul_of_pos_right m hk).trans (by omega)
  have hh : (m:ℝ) ≤ t := by exact_mod_cast hm
  have hc := fluct_mgf (m:=m) (n:=t-i) hk hs (by omega)
  rw [shifted_mean hi (fun w => Real.exp (s*fluct k m w - a))]
  simp only [Real.exp_sub, ← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right
    (hc.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hh (sq_nonneg s))))
    (Real.exp_nonneg _)

/-- A nonnegative majorant of the indicator |d| > 2s t. -/
def penalty (s : ℝ) (t : ℕ) (d : ℝ) : ℝ :=
  Real.exp (s*d - 2*s^2*t) + Real.exp ((-s)*d - 2*s^2*t)

lemma penalty_nonneg (s : ℝ) (t : ℕ) (d : ℝ) : 0 ≤ penalty s t d :=
  add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)

lemma penalty_small {s d : ℝ} {t : ℕ} (hs : 0 < s) (h : penalty s t d < 1) :
    |d| ≤ 2*s*t := by
  unfold penalty at h
  have h₊ : s*d - 2*s^2*t < 0 := Real.exp_lt_one_iff.mp
    (by linarith [Real.exp_pos ((-s)*d - 2*s^2*t)])
  have h₋ : (-s)*d - 2*s^2*t < 0 := Real.exp_lt_one_iff.mp
    (by linarith [Real.exp_pos (s*d - 2*s^2*t)])
  apply abs_le.mpr
  constructor <;> refine le_of_mul_le_mul_left ?_ hs <;> linarith

lemma penalty_mean {t i k m : ℕ} {s : ℝ} (hk : 0 < k) (hs : |s| ≤ 1)
    (hlen : i+m*k ≤ t) :
    (∑ w ∈ words t, mass w * penalty s t (fluct k m (w.drop i))) ≤
      2 * Real.exp (-(s^2)*(t:ℝ)) := by
  have h₊ := signed_tail (a:=2*s^2*t) hk hs hlen
  have h₋ := signed_tail (a:=2*s^2*t) (s:=-s) hk (by rw [abs_neg]; exact hs) hlen
  rw [neg_sq] at h₋
  simp only [penalty, mul_add, Finset.sum_add_distrib]
  rw [show -(s^2)*(t:ℝ) = (t:ℝ)*s^2 - 2*s^2*t by ring]
  linarith

/-! ## Union bound and transfer to the stopped code -/

def envelope (k t : ℕ) (s : ℝ) (w : Word) : ℝ :=
  penalty s t (fluct 1 (referenceLength k t) w) +
  ∑ i ∈ Finset.range k, penalty s t (fluct k (classSize k t) (w.drop i))

lemma envelope_nonneg (k t : ℕ) (s : ℝ) (w : Word) : 0 ≤ envelope k t s w :=
  add_nonneg (penalty_nonneg _ _ _) (Finset.sum_nonneg fun _ _ => penalty_nonneg _ _ _)

lemma envelope_mean {k t : ℕ} {s : ℝ}
    (hk : 0 < k) (ht : 3*k ≤ t) (hs : |s| ≤ 1) :
    (∑ w ∈ words t, mass w * envelope k t s w) ≤
      (2*((k:ℝ)+1)) * Real.exp (-(s^2)*(t:ℝ)) := by
  have hr := reference_room hk ht
  have h₀ : (∑ w ∈ words t, mass w * penalty s t (fluct 1 (referenceLength k t) w)) ≤
      2 * Real.exp (-(s^2)*(t:ℝ)) := by
    have hlen : 0 + referenceLength k t * 1 ≤ t := by omega
    simpa only [List.drop_zero] using penalty_mean (by decide : 0 < (1:ℕ)) hs hlen
  have h₁ : (∑ w ∈ words t, mass w *
      ∑ i ∈ Finset.range k, penalty s t (fluct k (classSize k t) (w.drop i))) ≤
      (k:ℝ) * (2 * Real.exp (-(s^2)*(t:ℝ))) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _i ∈ Finset.range k, 2 * Real.exp (-(s^2)*(t:ℝ)) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hlen : i + classSize k t * k ≤ t := by
          unfold referenceLength at hr
          omega
        exact penalty_mean hk hs hlen
      _ = _ := by simp
  unfold envelope
  rw [show (∑ w ∈ words t, mass w *
      (penalty s t (fluct 1 (referenceLength k t) w) +
        ∑ i ∈ Finset.range k, penalty s t (fluct k (classSize k t) (w.drop i)))) =
      (∑ w ∈ words t, mass w * penalty s t (fluct 1 (referenceLength k t) w)) +
      (∑ w ∈ words t, mass w *
        ∑ i ∈ Finset.range k, penalty s t (fluct k (classSize k t) (w.drop i))) by
          simp only [mul_add, Finset.sum_add_distrib]]
  linarith

def frequency (k t x : ℕ) : ℝ := J k t x / t

def frequencyBad (a X t k : ℕ) (η : ℝ) : Finset ℕ :=
  (survivors a X t).filter fun x => η < |frequency k t x - rate k|

def frequencyError (a X k : ℕ) (η : ℝ) : ℝ :=
  ((frequencyBad a X (horizon X) k η).card:ℝ) / (survivors a X (horizon X)).card

lemma envelope_covers {k t x : ℕ} {w : Word} {s η : ℝ}
    (hk : 0 < k) (ht : 0 < t) (hs : 0 < s)
    (hsl : 4*((k:ℝ)+1)*s ≤ η) (hbig : 2*(5*(k:ℝ)+2) ≤ η*t)
    (hw : w.length=t) (he : cut w t = stopped t x)
    (hbad : η < |frequency k t x - rate k|) :
    1 ≤ envelope k t s w := by
  by_contra! hb
  let g : ℕ → ℝ := fun i => penalty s t (fluct k (classSize k t) (w.drop i))
  have hg : ∀ i ∈ Finset.range k, 0 ≤ g i := fun _ _ => penalty_nonneg _ _ _
  have hsum : 0 ≤ ∑ i ∈ Finset.range k, g i := Finset.sum_nonneg hg
  change penalty s t (fluct 1 (referenceLength k t) w) + (∑ i ∈ Finset.range k, g i) < 1 at hb
  have h₀ := penalty_small hs (show penalty s t (fluct 1 (referenceLength k t) w) < 1
    by linarith)
  have hi : ∀ i < k, |fluct k (classSize k t) (w.drop i)| ≤ 2*s*t := by
    intro i hi
    have hle := Finset.single_le_sum hg (Finset.mem_range.mpr hi)
    apply penalty_small hs
    change g i < 1
    linarith [penalty_nonneg s t (fluct 1 (referenceLength k t) w)]
  have h₁ := trigger_comparison hk hw he h₀ hi
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hu : |J k t x - (t:ℝ)*rate k| ≤ η*t := by
    linarith [mul_le_mul_of_nonneg_right hsl ht'.le]
  have hfreq : frequency k t x - rate k = (J k t x - (t:ℝ)*rate k)/t := by
    rw [frequency]
    field_simp <;> ring
  rw [hfreq, abs_div, abs_of_pos ht'] at hbad
  exact (not_lt_of_ge hu) ((lt_div_iff₀ ht').mp hbad)

lemma bad_stop_bound {k t : ℕ} {s η : ℝ} (E : Finset ℕ)
    (hk : 0 < k) (ht : 3*k ≤ t) (hs : 0 < s) (hs' : |s| ≤ 1)
    (hsl : 4*((k:ℝ)+1)*s ≤ η) (hbig : 2*(5*(k:ℝ)+2) ≤ η*t)
    (hE : ∀ x ∈ E, η < |frequency k t x - rate k|) :
    (∑ w ∈ E.image (stopped t), mass w) ≤
      (2*((k:ℝ)+1)) * Real.exp (-(s^2)*(t:ℝ)) := by
  rw [stop_mass, Finset.sum_filter]
  refine le_trans ?_ (envelope_mean hk ht hs')
  refine Finset.sum_le_sum ?_
  intro w hw
  by_cases he : cut w t ∈ E.image (stopped t)
  · rw [if_pos he]
    obtain ⟨x,hx,heq⟩ := Finset.mem_image.mp he
    exact le_mul_of_one_le_right (mass_pos w).le (envelope_covers hk (by omega) hs
      hsl hbig (mem_words.mp hw) heq.symm (hE x hx))
  · rw [if_neg he]
    exact mul_nonneg (mass_pos w).le (envelope_nonneg _ _ _ _)

/-- In the full interval the bad count is bounded by the exponentially
    small product-weight term plus at most t small starting integers. -/
theorem frequency_numerator {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ X : ℕ in atTop, ∀ a : ℕ,
      let t := horizon X
      ((frequencyBad a X t k η).card:ℝ) ≤ (t:ℝ) +
        price * X * R^t * ((2*((k:ℝ)+1))*Real.exp (-(s^2)*(t:ℝ))) := by
  let s := min 1 (η/(4*((k:ℝ)+1)))
  have hs : 0 < s := lt_min one_pos (by positivity)
  have hs' : |s| ≤ 1 := by rw [abs_of_pos hs]; exact min_le_left _ _
  have hsl : 4*((k:ℝ)+1)*s ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨s,hs,?_⟩
  filter_upwards [eventually_horizon (3*(k:ℝ)),
    eventually_horizon (2*(5*(k:ℝ)+2)/η)] with X ht hbig
  intro a
  let t := horizon X
  have h₁ : 3*k ≤ t := by exact_mod_cast ht.le
  have h₂ : 2*(5*(k:ℝ)+2) ≤ η*t := by
    rw [mul_comm η]
    exact ((div_lt_iff₀ hη).mp hbig).le
  let E := (frequencyBad a X t k η).filter fun x => t ≤ x
  have he : ∀ x ∈ E, x ∈ interval a X ∧ NoDrop t x ∧ t ≤ x := by
    intro x hx
    obtain ⟨hb,hl⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx',_⟩ := Finset.mem_filter.mp hb
    exact ⟨(Finset.mem_filter.mp hx').1,(Finset.mem_filter.mp hx').2,hl⟩
  have hb : ∀ x ∈ E, η < |frequency k t x - rate k| :=
    fun _ hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  have hm := bad_stop_bound E hk h₁ hs hs' hsl h₂ hb
  have hp := price_pos
  have hR := R_pos
  have hlarge := transfer_large E (a:=a) (X:=X) (t:=t) (by omega) rfl he
  exact (charge_small (frequencyBad a X t k η) t).trans (add_le_add le_rfl
    (hlarge.trans (mul_le_mul_of_nonneg_left hm (by positivity))))

/-! ## The probability limit in equation (5) -/

lemma exponential_tail {s B : ℝ} (hs : 0 < s) :
    ∀ᶠ X : ℕ in atTop,
      (horizon X:ℝ)^4 * (B*Real.exp (-(s^2)*(horizon X:ℝ))) ≤ 1 := by
  filter_upwards [eventually_horizon (B*5^5/(s^2)^5)] with X hX
  let t : ℝ := horizon X
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have hh : B*5^5 ≤ t*(s^2)^5 := ((div_lt_iff₀ (by positivity)).mp hX).le
  have hlarge : t^4*B ≤ Real.exp (s^2*t) := by
    calc
      _ ≤ (s^2*t/5)^5 := by linarith [mul_le_mul_of_nonneg_left hh (pow_nonneg ht 4)]
      _ ≤ Real.exp ((↑(5:ℕ):ℝ)*(s^2*t/5)) := exp_monomial _ (by positivity) _
      _ = _ := by congr 1; push_cast; ring
  change t^4 * (B*Real.exp (-(s^2)*t)) ≤ 1
  rw [neg_mul, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv,
    div_le_one (Real.exp_pos _)]
  exact hlarge

/-- Generic consequence of (3).  Both exponentials have already been
    bounded by t⁻⁴.  D and N denote the two actual cardinalities. -/
lemma transfer_ratio {A D N X W : ℝ} {t : ℕ}
    (hA : 0 < A) (hX : 0 < X) (ht : 1 ≤ (t:ℝ)) (hN : 0 ≤ N)
    (hden : A*X*R^t ≤ D*t*Real.sqrt (t:ℝ))
    (hnum : N ≤ (t:ℝ) + price*X*R^t*W)
    (hsm : (t:ℝ) ≤ 2*X*R^t*((t:ℝ)/(2*R)^t))
    (hs : (t:ℝ)^4 * ((t:ℝ)/(2*R)^t) ≤ 1)
    (hw : (t:ℝ)^4 * W ≤ 1) :
    0 < D ∧ (t:ℝ)*(N/D) ≤ (2+price)/A := by
  have hR := R_pos
  have hp := price_pos
  have ht' : 0 < (t:ℝ) := zero_lt_one.trans_le ht
  have hD : 0 < D := by
    by_contra! hd
    have hu := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hd ht'.le) (Real.sqrt_nonneg (t:ℝ))
    exact (not_lt_of_ge (hden.trans hu)) (by positivity)
  have hbound : (t:ℝ)^4 * N ≤ (2+price)*X*R^t := by
    calc
      _ ≤ (t:ℝ)^4 * (2*X*R^t*((t:ℝ)/(2*R)^t) + price*X*R^t*W) :=
        mul_le_mul_of_nonneg_left (hnum.trans (add_le_add hsm le_rfl)) (by positivity)
      _ = 2*X*R^t*((t:ℝ)^4*((t:ℝ)/(2*R)^t)) +
          price*X*R^t*((t:ℝ)^4*W) := by ring
      _ ≤ 2*X*R^t*1 + price*X*R^t*1 := add_le_add
        (mul_le_mul_of_nonneg_left hs (by positivity))
        (mul_le_mul_of_nonneg_left hw (by positivity))
      _ = _ := by ring
  have hlen : (t:ℝ)*((t:ℝ)*Real.sqrt (t:ℝ)) ≤ (t:ℝ)^4 := by
    have hS : Real.sqrt (t:ℝ) ≤ (t:ℝ) :=
      (Real.sqrt_le_left ht'.le).mpr (by nlinarith)
    calc
      _ ≤ (t:ℝ)*((t:ℝ)*(t:ℝ)) := by gcongr
      _ = (t:ℝ)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ ht (by decide : 3 ≤ (4:ℕ))
  refine ⟨hD, ?_⟩
  rw [← mul_div_assoc, div_le_div_iff₀ hD hA]
  refine le_of_mul_le_mul_right ?_ (mul_pos hX (pow_pos hR t))
  calc
    _ = ((t:ℝ)*N) * (A*X*R^t) := by ring
    _ ≤ ((t:ℝ)*N) * (D*t*Real.sqrt (t:ℝ)) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    _ = (t:ℝ)*((t:ℝ)*Real.sqrt (t:ℝ)) * (N*D) := by ring
    _ ≤ (t:ℝ)^4 * (N*D) := mul_le_mul_of_nonneg_right hlen (by positivity)
    _ = ((t:ℝ)^4 * N) * D := by ring
    _ ≤ ((2+price)*X*R^t)*D := mul_le_mul_of_nonneg_right hbound hD.le
    _ = _ := by ring

/-- The fixed-k limit in probability is also uniform over translated intervals. -/
theorem frequency_uniform (k : ℕ) (hk : 3 ≤ k) (η : ℝ) (hη : 0 < η) :
    ∀ δ : ℝ, 0 < δ → ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ a : ℕ, 0 < a →
      0 < (survivors a X (horizon X)).card ∧ frequencyError a X k η < δ := by
  intro δ hδ
  obtain ⟨s,hs,hnum⟩ := frequency_numerator (k:=k) (by omega) hη
  obtain ⟨A,hA,hden⟩ := denominator
  apply eventually_atTop.mp
  filter_upwards [eventually_ten,hnum, exponential_tail (B:=2*((k:ℝ)+1)) hs,
    eventually_horizon (6^6 / (Real.log (2*R))^6),
    eventually_horizon (((2+price)/A)/δ)] with X hX hn hw hb hd
  intro a _ha
  let t := horizon X
  have ht : 0 < t := by change 10 ≤ t at hX; omega
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have hpos : 0 < (X:ℝ) := by
    exact_mod_cast (horizon_bounds (X:=X) ht rfl).2.2
  have hN : 0 ≤ ((frequencyBad a X t k η).card:ℝ) := Nat.cast_nonneg _
  obtain ⟨hD,hbound⟩ := transfer_ratio hA hpos ht' hN
    (hden a X t hX rfl) (hn a) (small_normalization (X:=X) ht rfl)
    (small_power hb.le) hw
  constructor
  · exact_mod_cast hD
  · refine lt_of_mul_lt_mul_left ?_ (Nat.cast_nonneg t : 0 ≤ (t:ℝ))
    exact hbound.trans_lt ((div_lt_iff₀ hδ).mp hd)

/-- Paper (5).  The probability of any fixed positive deviation goes to zero.
    The finite sample and the event are given by frequencyBad, J and J_card. -/
theorem paper_eq_five (k : ℕ) (hk : 3 ≤ k) (a : ℕ → ℕ) (ha : ∀ X, 0 < a X)
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun X => frequencyError (a X) X k η) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨N,hN⟩ := frequency_uniform k hk η hη δ hδ
  refine eventually_atTop.mpr ⟨N, fun X hX => ?_⟩
  have hnn : 0 ≤ frequencyError (a X) X k η := by unfold frequencyError; positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact (hN X hX (a X) (ha X)).2

end Hailstone
end
