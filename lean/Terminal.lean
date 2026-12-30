import Positive
import Growth

/-!
# Direct estimate, Theorem 18, part I: parsing to the last odd input
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.
The terminal segment is observed only partially. Its remaining time d
counts ordinary steps starting at the final odd input strictly before t.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

def Valid (v : Tiles) : Prop := ∀ a ∈ v, 1 ≤ a
def lastBits (t : ℕ) (v : Tiles) := terminalBits (t-duration v)
def withEnd (v : Tiles) (b : ℕ) := tileWord v ++ needle b
def Terminal (t : ℕ) (v : Tiles) (x : ℕ) : Prop :=
  Valid v ∧ duration v < t ∧ Reads (withEnd v (lastBits t v)) x

def gap (x : ℕ) := valuation (C x)
def nextOdd (x : ℕ) := C^[gap x] (C x)
def lastOdd (v : Tiles) (x : ℕ) := C^[duration v] x

lemma run_exact {x : ℕ} (hx : 0 < x) : Run (valuation x) x := by
  have hn : ¬ 2^(valuation x+1) ∣ x := by
    rw [valuation_iff hx]
    omega
  obtain ⟨h,hh,hr⟩ := run_bounded hn
  have hu := (run_valuation hr).2
  rw [valuation_iff hx] at hu
  have he : h=valuation x := by omega
  rw [← he]
  exact hr

lemma gap_run {x : ℕ} (hx : 0 < x) : Run (gap x) (C x) := run_exact (C_pos hx)

lemma gap_pos {x : ℕ} (hx : 0 < x) (hb : bit x = true) : 1 ≤ gap x := by
  by_contra! h
  have hh := gap_run hx
  rw [show gap x = 0 by omega,run_zero,odd_C_even hb] at hh
  contradiction

lemma nextOdd_pos {x : ℕ} (hx : 0 < x) : 0 < nextOdd x :=
  iterate_pos (C_pos hx) _

lemma nextOdd_odd {x : ℕ} (hx : 0 < x) : bit (nextOdd x) = true :=
  run_odd (gap_run hx)

lemma valid_cons (a : ℕ) (v : Tiles) : Valid (a::v) ↔ 1 ≤ a ∧ Valid v := by
  simp [Valid]

lemma valid_stats {v : Tiles} (hv : Valid v) :
    (tileWord v).length = v.sum ∧ ones (tileWord v) = v.length := by
  induction v with
  | nil => simp [tileWord]
  | cons a v ih =>
    obtain ⟨ha,hv⟩ := (valid_cons _ _).mp hv
    obtain ⟨hl,ho⟩ := ih hv
    have he : tileWord (a::v) = needle a ++ tileWord v := rfl
    have hn : ones (needle a) = 1 := by simp [needle,ones,List.count_cons,List.count_replicate]
    rw [he,List.length_append,needle_len ha,hl,ones_append,hn,ho,
      List.length_cons,List.sum_cons]
    omega

lemma valid_bound {v : Tiles} (hv : Valid v) (a : ℕ) (ha : a ∈ v) :
    a ≤ v.sum := by
  induction v with
  | nil => simp at ha
  | cons b v ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp ha with he|he
    · omega
    · exact (ih ((valid_cons _ _).mp hv).2 he).trans (Nat.le_add_left _ _)

lemma terminal_head (v : Tiles) (b : ℕ) : ∃ u : Word, withEnd v b = true::u := by
  cases v with
  | nil => exact ⟨leadingZeros (b-1),rfl⟩
  | cons a v => exact ⟨(leadingZeros (a-1) ++ tileWord v) ++ needle b,rfl⟩

lemma terminal_reads_cons {x a : ℕ} (hx : 0 < x) (ha : 1 ≤ a) (v : Tiles) (b : ℕ) :
    Reads (withEnd (a::v) b) x ↔
      bit x = true ∧ a = gap x ∧ Reads (withEnd v b) (nextOdd x) := by
  cases a with
  | zero => omega
  | succ i =>
    obtain ⟨w,hw⟩ := terminal_head v b
    have he : withEnd ((i+1)::v) b = true :: (leadingZeros i ++ withEnd v b) := by
      simp [withEnd,tileWord,needle,leadingZeros]
    rw [he,reads_cons,hw,reads_leading]
    constructor
    · rintro ⟨hb,hr,hd⟩
      have hc : C (C x) = T x := by
        have hc := clocks x
        rw [hb] at hc
        exact hc
      have hh : Run (i+1) (C x) :=
        (run_succ _ _).mpr ⟨odd_C_even hb,by rw [hc];exact hr⟩
      have hg := run_unique hh (gap_run hx)
      refine ⟨hb,hg,?_⟩
      rw [nextOdd,← hg,Function.iterate_succ_apply,hc]
      exact hd
    · rintro ⟨hb,hg,hd⟩
      have hc : C (C x) = T x := by
        have hc := clocks x
        rw [hb] at hc
        exact hc
      have hh := gap_run hx
      rw [← hg,run_succ,hc] at hh
      rw [nextOdd,← hg,Function.iterate_succ_apply,hc] at hd
      exact ⟨hb,hh.2,hd⟩

lemma needle_reads {x b : ℕ} (hx : 0 < x) (hb : 0 < b) :
    Reads (needle b) x ↔ bit x = true ∧ b ≤ gap x := by
  rw [Reads,needle_len hb,← trigger_iff hb,Trigger,valuation_iff (C_pos hx)]
  <;> rfl

lemma terminal_nil {x : ℕ} (hx : 0 < x) (t : ℕ) :
    Terminal t [] x ↔ 0 < t ∧ bit x = true ∧ t ≤ gap x+1 := by
  have hh : withEnd [] (lastBits t []) = needle (terminalBits t) := by
    simp [withEnd,tileWord,lastBits]
  rw [Terminal,hh,duration_nil,needle_reads hx (show 0 < terminalBits t by
    unfold terminalBits;omega)]
  constructor
  · rintro ⟨_,ht,hb,hh⟩
    unfold terminalBits at hh
    exact ⟨ht,hb,by omega⟩
  · rintro ⟨ht,hb,hh⟩
    refine ⟨by simp [Valid],ht,hb,?_⟩
    have := gap_pos hx hb
    unfold terminalBits
    omega

lemma terminal_cons {x : ℕ} (hx : 0 < x) (a t : ℕ) (v : Tiles) :
    Terminal t (a::v) x ↔ bit x = true ∧ a = gap x ∧ a+1 < t ∧
      Terminal (t-(a+1)) v (nextOdd x) := by
  have he : lastBits t (a::v) = lastBits (t-(a+1)) v := by
    rw [lastBits,lastBits,duration_cons,Nat.sub_sub]
  constructor
  · rintro ⟨h,h₀,h₁⟩
    obtain ⟨ha,hv⟩ := (valid_cons _ _).mp h
    rw [he,terminal_reads_cons hx ha] at h₁
    rw [duration_cons] at h₀
    exact ⟨h₁.1,h₁.2.1,by omega,hv,by omega,h₁.2.2⟩
  · rintro ⟨hb,hg,ht,hv,h₀,h₁⟩
    have ha : 1 ≤ a := by rw [hg];exact gap_pos hx hb
    refine ⟨(valid_cons _ _).mpr ⟨ha,hv⟩,by rw [duration_cons];omega,?_⟩
    rw [he,terminal_reads_cons hx ha]
    exact ⟨hb,hg,h₁⟩

theorem terminal_exists {t x : ℕ} (ht : 0 < t) (hx : 0 < x) (hb : bit x = true) :
    ∃ v : Tiles, Terminal t v x := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    rcases le_or_gt t (gap x+1) with h|h
    · exact ⟨[],(terminal_nil hx t).mpr ⟨ht,hb,h⟩⟩
    obtain ⟨v,hv⟩ := ih (t-(gap x+1)) (by omega) (by omega)
      (nextOdd_pos hx) (nextOdd_odd hx)
    exact ⟨gap x::v,(terminal_cons hx _ _ _).mpr ⟨hb,rfl,h,hv⟩⟩

theorem terminal_unique {t x : ℕ} {v w : Tiles} (hx : 0 < x)
    (hv : Terminal t v x) (hw : Terminal t w x) : v = w := by
  induction v generalizing t x w with
  | nil =>
    cases w with
    | nil => rfl
    | cons a w =>
      have h := (terminal_nil hx t).mp hv
      have h' := (terminal_cons hx a t w).mp hw
      omega
  | cons a v ih =>
    obtain ⟨hb,ha,h₀,hv⟩ := (terminal_cons hx _ _ _).mp hv
    cases w with
    | nil => have := (terminal_nil hx t).mp hw; omega
    | cons b w =>
      obtain ⟨_,hb',_,hw⟩ := (terminal_cons hx _ _ _).mp hw
      have e := ha.trans hb'.symm
      subst b
      exact congrArg (List.cons a) (ih (nextOdd_pos hx) hv hw)

/-! ## Testing all prefixes by the complete endpoints and the final time -/

lemma run_even {h x : ℕ} (hr : Run h x) {i : ℕ} (hi : i < h) :
    bit (C^[i] x) = false := by
  induction i generalizing h x with
  | zero =>
    cases h with
    | zero => omega
    | succ h => exact ((run_succ _ _).mp hr).1
  | succ i ih =>
    cases h with
    | zero => omega
    | succ h =>
      rw [Function.iterate_succ_apply]
      exact ih ((run_succ _ _).mp hr).2 (by omega)

lemma run_no_ones {h x i : ℕ} (hr : Run h x) (hi : i ≤ h) : ordinaryOnes i x = 0 := by
  unfold ordinaryOnes
  refine Finset.sum_eq_zero ?_
  intro j hj
  have h := run_even hr ((Finset.mem_range.mp hj).trans_le hi)
  simp [h]

lemma gain_add (j k x : ℕ) :
    gain (j+k) x = gain j x + gain k (C^[j] x) := by
  rw [gain,gain,gain,ordinary_add,Nat.cast_add,Nat.cast_add]
  ring

lemma gain_at_first {x j : ℕ} (hx : 0 < x) (hb : bit x = true) (hj : 0 < j)
    (hu : j ≤ gap x+1) :
    gain j x = (1+theta)-(j:ℝ) := by
  have hn : ordinaryOnes j x = 1 := by
    cases j with
    | zero => omega
    | succ j =>
      rw [ordinary_succ,run_no_ones (gap_run hx) (by omega),hb]
      <;> rfl
  rw [gain,hn,Nat.cast_one,mul_one]

def Advances (A : ℝ) (t x : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ t → 0 < A + gain j x

def reserve (A : ℝ) (v : Tiles) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ v.length → 0 < A + tileHeight (v.take i)

def lineTest (A : ℝ) (t : ℕ) (v : Tiles) : Prop :=
  reserve A v ∧ (t:ℝ) < A+(1+theta)*((v.length:ℝ)+1)

lemma advance_split (A : ℝ) {t s : ℕ} (hs : s ≤ t) (x : ℕ) :
    Advances A t x ↔ Advances A s x ∧ Advances (A+gain s x) (t-s) (C^[s] x) := by
  constructor
  · intro h
    refine ⟨fun j hj hu => h j hj (hu.trans hs),?_⟩
    intro j hj hu
    have hh := h (s+j) (by omega) (by omega)
    rw [gain_add] at hh
    linarith
  · rintro ⟨h₀,h₁⟩ j hj hu
    rcases le_or_gt j s with h|h
    · exact h₀ j hj h
    have hh := h₁ (j-s) (by omega) (by omega)
    have he : gain j x = gain s x + gain (j-s) (C^[s] x) := by
      rw [← gain_add,Nat.add_sub_of_le h.le]
    linarith

lemma advance_first (A : ℝ) {t x : ℕ} (hx : 0 < x) (hb : bit x = true)
    (ht : 0 < t) (hu : t ≤ gap x+1) :
    Advances A t x ↔ (t:ℝ) < A+(1+theta) := by
  constructor
  · intro h
    have h' := h t ht le_rfl
    rw [gain_at_first hx hb ht hu] at h'
    linarith
  · intro h j hj hl
    have hl' : (j:ℝ) ≤ t := by exact_mod_cast hl
    rw [gain_at_first hx hb hj (hl.trans hu)]
    linarith

lemma tileHeight_cons (a : ℕ) (v : Tiles) :
    tileHeight (a::v) = theta-a+tileHeight v := by
  simp only [tileHeight,List.length_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
  ring

lemma reserve_cons (A : ℝ) (a : ℕ) (v : Tiles) :
    reserve A (a::v) ↔ 0 < A+(theta-a) ∧ reserve (A+(theta-a)) v := by
  constructor
  · intro h
    constructor
    · have h₀ := h 1 (by decide) (by rw [List.length_cons];omega)
      simpa [tileHeight] using h₀
    · intro i hi hu
      have h₁ := h (i+1) (by omega) (by rw [List.length_cons];omega)
      rw [List.take_succ_cons, tileHeight_cons] at h₁
      linarith
  · rintro ⟨h₀,h₁⟩ i hi hu
    rw [List.length_cons] at hu
    cases i with
    | zero => omega
    | succ i =>
      rw [List.take_succ_cons,tileHeight_cons]
      by_cases h : i = 0
      · simpa [h,tileHeight] using h₀
      · have hh := h₁ i (by omega) (by omega)
        linarith

lemma line_cons (A : ℝ) {t a : ℕ} (h : a+1 < t) (v : Tiles) :
    lineTest A t (a::v) ↔
      0 < A+(theta-a) ∧ lineTest (A+(theta-a)) (t-(a+1)) v := by
  rw [lineTest, reserve_cons, and_assoc,lineTest,List.length_cons,
    Nat.cast_add,Nat.cast_one,Nat.cast_sub h.le,Nat.cast_add,Nat.cast_one]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor <;> intro hh <;> linarith

lemma terminal_advance {t x : ℕ} {v : Tiles} (hx : 0 < x)
    (ht : Terminal t v x) (A : ℝ) : Advances A t x ↔ lineTest A t v := by
  induction v generalizing A x t with
  | nil =>
    obtain ⟨ht,hb,hu⟩ := (terminal_nil hx t).mp ht
    rw [advance_first A hx hb ht hu]
    simp [lineTest,reserve]
  | cons a v ih =>
    obtain ⟨hb,ha,hs,hw⟩ := (terminal_cons hx _ _ _).mp ht
    have h₁ : gain (a+1) x = theta-a := by
      rw [gain_at_first hx hb (by omega) (by omega),Nat.cast_succ]
      ring
    have h₂ : C^[a+1] x = nextOdd x := by rw [ha,Function.iterate_succ_apply] <;> rfl
    rw [advance_split A hs.le,advance_first A hx hb (by omega) (by omega),h₁,h₂,
      ih (nextOdd_pos hx) hw, line_cons A hs, Nat.cast_succ]
    exact and_congr_left fun _ => by constructor <;> intro h <;> linarith

lemma terminal_positive {t x : ℕ} {v : Tiles} (hx : 0 < x) (ht : Terminal t v x) :
    Advances 0 t x ↔ LinearPositive v t := by
  rw [terminal_advance hx ht]
  simp only [lineTest,reserve,LinearPositive,zero_add]

lemma linear_odd {x t : ℕ} (ht : 0 < t) (hp : Advances 0 t x) : bit x = true := by
  have h := hp 1 (by decide) ht
  cases hb : bit x with
  | true => rfl
  | false => simp [gain,ordinaryOnes,hb] at h

lemma linear_survives {x t : ℕ} (hp : Advances 0 t x) : NoDrop t x := by
  intro j hj
  by_cases h : j=0
  · subst j; exact le_rfl
  have hh := hp j (by omega) hj
  have hl : 1 ≤ two (gain j x) := by
    rw [← two_zero]
    exact two_mono (by linarith)
  have h' := (paper_eq_nineteen (t:=t) (j:=j) (by omega) x).1
  have hu : (x:ℝ) ≤ C^[j] x := (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans h'
  exact_mod_cast hu

def linearSet (a X t : ℕ) := (interval a X).filter (Advances 0 t)

lemma linear_subset (a X t : ℕ) : linearSet a X t ⊆ survivors a X t := by
  intro x hx
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hi,linear_survives hp⟩

/-! ## Weights of complete and partially observed tiles -/

lemma reads_append (w v : Word) (x : ℕ) :
    Reads (w++v) x ↔ Reads w x ∧ Reads v (T^[w.length] x) := by
  constructor
  · exact bits_split
  · intro h
    unfold Reads at *
    rw [List.length_append,bits_add,h.1,h.2]

lemma tileClock {v : Tiles} (hv : Valid v) : cost (tileWord v) = duration v := by
  rw [cost,(valid_stats hv).1,(valid_stats hv).2,duration]

lemma reads_end {x b : ℕ} {v : Tiles} (hx : 0 < x) (hv : Valid v) (hb : 0 < b) :
    Reads (withEnd v b) x ↔ Reads (tileWord v) x ∧
      bit (lastOdd v x) = true ∧ b ≤ gap (lastOdd v x) := by
  rw [withEnd, reads_append]
  refine and_congr_right fun hw => ?_
  have he : T^[(tileWord v).length] x = lastOdd v x := by
    rw [← cost_clock,show bits (tileWord v).length x = tileWord v from hw,tileClock hv]
    <;> rfl
  rw [he]
  exact needle_reads (iterate_pos hx _) hb

lemma lastBits_pos (t : ℕ) (v : Tiles) : 0 < lastBits t v :=
  lt_of_lt_of_le (by decide : 0 < (1:ℕ)) (le_max_left _ _)

lemma terminal_end_gap {x t : ℕ} {v : Tiles} (hx : 0 < x) (ht : Terminal t v x) :
    Reads (tileWord v) x ∧ bit (lastOdd v x) = true ∧ lastBits t v ≤ gap (lastOdd v x) :=
  (reads_end hx ht.1 (lastBits_pos _ _)).mp ht.2.2

lemma terminal_long {x t : ℕ} {v : Tiles} (hx : 0 < x) (ht : Terminal t v x)
    {m : ℕ} (_hb : lastBits t v ≤ m) :
    Reads (withEnd v (m+1)) x ↔ m < gap (lastOdd v x) := by
  obtain ⟨hr,ho,_⟩ := terminal_end_gap hx ht
  rw [reads_end hx ht.1 (Nat.succ_pos _), and_iff_right hr, and_iff_right ho]
  <;> omega

lemma clusters_odd {x : ℕ} (hx : bit x = true) (m t : ℕ) :
    (clusters m t x:ℝ) = J (m+1) t x := by
  have hn : ¬ 2^(m+1) ∣ x := run_safe ((run_zero x).mpr hx) (Nat.zero_le _)
  rw [cluster_count,flag,if_neg hn,add_zero]

lemma J_run {h x : ℕ} (hr : Run h x) {j : ℕ} (hj : j ≤ h) (k : ℕ) : J k j x = 0 := by
  unfold J
  refine Finset.sum_eq_zero ?_
  intro i hi
  have h := run_even hr ((Finset.mem_range.mp hi).trans_le hj)
  simp [flag,Trigger,h]

lemma J_first {x t : ℕ} (hx : 0 < x) (hb : bit x = true) (ht : 0 < t)
    (hu : t ≤ gap x+1) (m : ℕ) :
    J (m+1) t x = ((if m < gap x then 1 else 0 : ℕ):ℝ) := by
  have he : Trigger (m+1) x ↔ m < gap x := by
    rw [Trigger, and_iff_right hb, valuation_iff (C_pos hx)]
    <;> rfl
  have h₁ : J (m+1) 1 x = flag (Trigger (m+1) x) := by simp [J]
  have el : J (m+1) t x = J (m+1) 1 x + J (m+1) (t-1) (C x) := by
    have h := J_add (m+1) 1 (t-1) x
    rw [show 1+(t-1)=t by omega] at h
    exact h
  rw [el,h₁,J_run (gap_run hx) (by omega),add_zero,he]
  by_cases hh : m < gap x <;> simp [hh,flag]

lemma weight_first (m : ℕ) (u : ℝ) (a : ℕ) :
    u^(if m<a then (1:ℕ) else 0) = tileWeight m u a := by
  by_cases h : m < a
  · simp [tileWeight,h,not_le.mpr h]
  · simp [tileWeight,h,le_of_not_gt h]

lemma terminal_starts_odd {t x : ℕ} {v : Tiles} (hx : 0 < x) (ht : Terminal t v x) :
    bit x = true := by
  cases v with
  | nil => exact ((terminal_nil hx _).mp ht).2.1
  | cons a v => exact ((terminal_cons hx _ _ _).mp ht).1

theorem terminal_weight {t x : ℕ} {v : Tiles} (hx : 0 < x) (ht : Terminal t v x)
    (m : ℕ) (u : ℝ) :
    u^clusters m t x = prefixWeight m u v * tileWeight m u (gap (lastOdd v x)) := by
  induction v generalizing t x with
  | nil =>
    obtain ⟨hp,hb,hu⟩ := (terminal_nil hx _).mp ht
    have he : clusters m t x = (if m < gap x then (1:ℕ) else 0) := by
      exact_mod_cast (clusters_odd hb m t).trans (J_first hx hb hp hu m)
    have hl : lastOdd [] x = x := rfl
    rw [he,weight_first,hl]
    simp [prefixWeight]
  | cons a v ih =>
    obtain ⟨hb,ha,hs,hv⟩ := (terminal_cons hx _ _ _).mp ht
    have hc : C^[a+1] x = nextOdd x := by rw [ha,Function.iterate_succ_apply] <;> rfl
    have he : (clusters m t x:ℝ) = ((if m<a then (1:ℕ) else 0):ℝ) +
        (clusters m (t-(a+1)) (nextOdd x):ℝ) := by
      have hj := J_add (m+1) (a+1) (t-(a+1)) x
      rw [Nat.add_sub_of_le hs.le,hc,J_first (t:=a+1) hx hb (by omega) (by omega)] at hj
      rw [clusters_odd hb,clusters_odd (nextOdd_odd hx),hj]
      rw [ha]
    have he' : clusters m t x = (if m<a then (1:ℕ) else 0) +
        clusters m (t-(a+1)) (nextOdd x) := by exact_mod_cast he
    have hl : lastOdd (a::v) x = lastOdd v (nextOdd x) := by
      rw [lastOdd,duration_cons,Nat.add_comm (a+1),Function.iterate_add_apply,hc]
      <;> rfl
    have hw : prefixWeight m u (a::v) = tileWeight m u a * prefixWeight m u v := by
      simp [prefixWeight]
    rw [he',pow_add,weight_first,ih (nextOdd_pos hx) hv,hw,hl,mul_assoc]

lemma prefixWeight_bounds {m : ℕ} {u : ℝ} (ha : Admissible m u) (v : Tiles) :
    0 ≤ prefixWeight m u v ∧ prefixWeight m u v ≤ 1 := by
  induction v with
  | nil => simp [prefixWeight]
  | cons a v ih =>
    have hw : prefixWeight m u (a::v) = tileWeight m u a * prefixWeight m u v := by
      simp [prefixWeight]
    rw [hw,tileWeight]
    split
    · simpa using ih
    · exact ⟨mul_nonneg ha.2.1 ih.1,
        (mul_le_of_le_one_right ha.2.1 ih.2).trans ha.2.2⟩

end Hailstone
end
