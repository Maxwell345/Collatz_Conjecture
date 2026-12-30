import Mathlib

/-!
# 冰雹穿幂定理 / Hailstone Divisibility Theorem

Uncompiled proof draft for peer review. Target: Lean 4 / mathlib v4.24.0.
Follows the released paper, Section 1, Theorem 1 (equations (1)–(4)).
The ordinary clock C counts 3x+1 and halving separately. T is only a code.
The main results are at the end of this file. The conclusions quantify over arbitrarily large X.
本文件为未编译的证明草稿，尚待 Lean 核验。
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

abbrev Word := List Bool

/-- The paper's ordinary Collatz map, extended to 0 for convenient coding. -/
def C (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def bit (x : ℕ) : Bool := if x % 2 = 0 then false else true

/-- Number of ordinary operations consumed by one shortcut. -/
def ticks (b : Bool) : ℕ := if b then 2 else 1

def bits : ℕ → ℕ → Word
  | 0, _ => []
  | n + 1, x => bit x :: bits n (T x)

def ones (w : Word) : ℕ := w.count true
def zeros (w : Word) : ℕ := w.count false
def cost (w : Word) : ℕ := w.length + ones w

/-- t = L = ceil(log₂ X); Nat.clog avoids a rounded real logarithm. -/
def horizon (X : ℕ) : ℕ := Nat.clog 2 X

def interval (a X : ℕ) := Finset.Ico a (a + X)

def NoDrop (t x : ℕ) : Prop := ∀ j : ℕ, j ≤ t → x ≤ C^[j] x

/-- Exactly H_k(x) ≤ t. In particular j = t counts, as does j = 0. -/
def Hit (k t x : ℕ) : Prop := ∃ j : ℕ, j ≤ t ∧ 2^k ∣ C^[j] x

def survivors (a X t : ℕ) := (interval a X).filter (NoDrop t)

def hits (a X t k : ℕ) := (survivors a X t).filter (Hit k t)

def misses (a X t k : ℕ) := (survivors a X t).filter (fun x => ¬ Hit k t x)

def proportion (a X k : ℕ) : ℝ :=
  (hits a X (horizon X) k).card / ((survivors a X (horizon X)).card : ℝ)

@[simp] lemma bits_length (n x : ℕ) : (bits n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [bits, ih]

@[simp] lemma ones_nil : ones [] = 0 := rfl
@[simp] lemma zeros_nil : zeros [] = 0 := rfl
@[simp] lemma ones_false (w : Word) : ones (false :: w) = ones w := by
  simp [ones, List.count_cons]
@[simp] lemma ones_true (w : Word) : ones (true :: w) = ones w + 1 := by
  simp [ones, List.count_cons]
@[simp] lemma zeros_false (w : Word) : zeros (false :: w) = zeros w + 1 := by
  simp [zeros, List.count_cons]
@[simp] lemma zeros_true (w : Word) : zeros (true :: w) = zeros w := by
  simp [zeros, List.count_cons]
@[simp] lemma ones_append (v w : Word) : ones (v ++ w) = ones v + ones w :=
  List.count_append
@[simp] lemma zeros_append (v w : Word) : zeros (v ++ w) = zeros v + zeros w :=
  List.count_append

lemma counts (w : Word) : ones w + zeros w = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp only [ones_false, ones_true, zeros_false,
      zeros_true, List.length_cons] <;> omega

@[simp] lemma cost_nil : cost [] = 0 := rfl

lemma cost_cons (b : Bool) (w : Word) : cost (b :: w) = cost w + ticks b := by
  cases b <;> simp [cost, ticks] <;> omega

@[simp] lemma cost_append (u v : Word) : cost (u ++ v) = cost u + cost v := by
  simp only [cost, List.length_append, ones_append]
  omega

lemma cost_bounds (w : Word) : w.length ≤ cost w ∧ cost w ≤ 2 * w.length := by
  have h := counts w
  unfold cost
  omega

lemma when_zero {x : ℕ} (h : bit x = false) :
    x % 2 = 0 ∧ 2 * T x = x ∧ C x = T x := by
  have h₀ : x % 2 = 0 := by
    by_contra hn
    simp [bit, hn] at h
  simp [h₀, C, T] <;> omega

lemma when_one {x : ℕ} (h : bit x = true) :
    x % 2 ≠ 0 ∧ 2 * T x = 3*x+1 ∧ C x = 3*x+1 := by
  have h₀ : x % 2 ≠ 0 := by
    intro hn
    simp [bit, hn] at h
  simp [h₀, C, T] <;> omega

lemma ordinary_half (x : ℕ) : x ≤ 2 * C x := by
  unfold C
  split <;> omega

lemma clocks (x : ℕ) : C^[ticks (bit x)] x = T x := by
  cases e : bit x with
  | false => exact (when_zero e).2.2
  | true =>
    change C (C x) = T x
    rw [(when_one e).2.2]
    have h : (3*x+1) % 2 = 0 := by have := (when_one e).1; omega
    rw [C, if_pos h]
    have := (when_one e).2.1
    omega

lemma cost_clock (n x : ℕ) : C^[cost (bits n x)] x = T^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [bits, cost_cons, Function.iterate_add_apply, clocks,
      ih, Function.iterate_succ_apply]

lemma bits_add (n m x : ℕ) :
    bits (n+m) x = bits n x ++ bits m (T^[n] x) := by
  induction n generalizing x with
  | zero => simp [bits]
  | succ n ih =>
    rw [Nat.succ_add, bits, bits, Function.iterate_succ_apply, ih] <;> rfl

lemma bits_split {x : ℕ} {u v : Word}
    (h : bits (u ++ v).length x = u ++ v) :
    bits u.length x = u ∧ bits v.length (T^[u.length] x) = v := by
  rw [List.length_append, bits_add] at h
  exact List.append_inj h (bits_length _ _)

/-- Eq. (2). A prepended odd digit contributes 3^(number of later ones).
    This is the Horner recursion for the paper's explicit sum B. -/
def offset : Word → ℕ
  | [] => 0
  | b :: w => 2 * offset w + if b then 3 ^ ones w else 0

lemma affine (n x : ℕ) :
    2^n * T^[n] x = 3 ^ ones (bits n x) * x + offset (bits n x) := by
  induction n generalizing x with
  | zero => simp [bits, offset]
  | succ n ih =>
    rw [Function.iterate_succ_apply, bits, pow_succ', mul_assoc, ih]
    cases e : bit x with
    | false =>
      simp only [ones_false, offset, Bool.false_eq_true, ↓reduceIte, add_zero]
      calc
        _ = 3 ^ ones (bits n (T x)) * (2*T x) + 2 * offset (bits n (T x)) := by ring
        _ = _ := by rw [(when_zero e).2.1]
    | true =>
      simp only [ones_true, offset, ↓reduceIte, pow_succ]
      calc
        _ = 3 ^ ones (bits n (T x)) * (2*T x) + 2 * offset (bits n (T x)) := by ring
        _ = _ := by rw [(when_one e).2.1]; ring

/-- The summand at index i in the displayed version of B(w) in (2). -/
def offsetTerm (w : Word) (i : ℕ) : ℕ :=
  if w[i]? = some true then 2^i * 3^(ones w - 1 - ones (w.take i)) else 0

lemma offset_shift (b : Bool) (w : Word) (i : ℕ) :
    offsetTerm (b::w) (i+1) = 2 * offsetTerm w i := by
  have he : ones (b::w) - 1 - ones ((b::w).take (i+1)) =
      ones w - 1 - ones (w.take i) := by
    rw [List.take_succ_cons]
    cases b <;> simp only [ones_false, ones_true] <;> omega
  unfold offsetTerm
  rw [List.getElem?_cons_succ, he, pow_succ']
  split <;> ring

lemma offset_sum (w : Word) :
    offset w = ∑ i ∈ Finset.range w.length, offsetTerm w i := by
  induction w with
  | nil => simp [offset]
  | cons b w ih =>
    have h₀ : offsetTerm (b::w) 0 = (if b then 3^ones w else 0) := by
      cases b <;> simp [offsetTerm]
    rw [offset, List.length_cons, Finset.sum_range_succ', h₀, ih, Finset.mul_sum]
    simp only [offset_shift]

theorem paper_eq_two (n x : ℕ) :
    2^n * T^[n] x = 3^ones (bits n x) * x +
      ∑ i ∈ Finset.range n, offsetTerm (bits n x) i := by
  rw [affine, offset_sum, bits_length]

/-! ## Residue cylinders and their multiplicity in a translated interval -/

lemma code_modEq {n x y : ℕ} (h : bits n x = bits n y) : x ≡ y [MOD 2^n] := by
  have h₁ := affine n x
  have h₂ := affine n y
  rw [h] at h₁
  have h₃ :
      3 ^ ones (bits n y) * x + offset (bits n y) ≡
      3 ^ ones (bits n y) * y + offset (bits n y) [MOD 2^n] := by
    rw [← h₁, ← h₂]
    have hx : 2^n * T^[n] x ≡ 0 [MOD 2^n] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have hy : 2^n * T^[n] y ≡ 0 [MOD 2^n] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    exact hx.trans hy.symm
  have hc : Nat.Coprime (2^n) (3 ^ ones (bits n y)) :=
    (show Nat.Coprime 2 3 by decide).pow _ _
  exact Nat.ModEq.cancel_left_of_coprime hc
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) h₃)

lemma bits_of_modEq {n x y : ℕ} (h : x ≡ y [MOD 2^n]) :
    bits n x = bits n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ'] at h
    have hr : x % 2 = y % 2 := Nat.ModEq.of_dvd (dvd_mul_right 2 (2^n)) h
    have hb : bit x = bit y := by rw [bit, bit, hr]
    have ht : T x ≡ T y [MOD 2^n] := by
      apply Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ) ≠ 0)
      cases e : bit y with
      | false =>
        rw [(when_zero (hb.trans e)).2.1, (when_zero e).2.1]
        exact h
      | true =>
        rw [(when_one (hb.trans e)).2.1, (when_one e).2.1]
        exact (h.mul_left 3).add_right 1
    rw [bits, bits, hb, ih ht]

theorem code_iff_modEq (n x y : ℕ) :
    bits n x = bits n y ↔ x ≡ y [MOD 2^n] :=
  ⟨code_modEq, bits_of_modEq⟩

def words : ℕ → Finset Word
  | 0 => {[]}
  | n+1 => (words n).image (List.cons false) ∪ (words n).image (List.cons true)

lemma images_disjoint (s t : Finset Word) :
    Disjoint (s.image (List.cons false)) (t.image (List.cons true)) := by
  apply Finset.disjoint_left.mpr
  intro w h₀ h₁
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h₀
  obtain ⟨u, _, heq⟩ := Finset.mem_image.mp h₁
  cases heq

lemma cons_inj (b : Bool) : Function.Injective (List.cons b) := by
  intro v w hv
  exact (List.cons.inj hv).2

@[simp] lemma mem_words {w : Word} {n : ℕ} : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words, Finset.mem_image]
    | cons b w => cases b <;> simp [words, Finset.mem_image, ih]

@[simp] lemma card_words (n : ℕ) : (words n).card = 2^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, Finset.card_union_of_disjoint (images_disjoint _ _),
      Finset.card_image_of_injective _ (cons_inj _),
      Finset.card_image_of_injective _ (cons_inj _), ih, pow_succ]
    omega

def layer (n k : ℕ) : Finset Word := (words n).filter fun w => ones w = k

@[simp] lemma mem_layer {w : Word} {n k : ℕ} :
    w ∈ layer n k ↔ w.length = n ∧ ones w = k := by simp [layer]

lemma layer_first (n : ℕ) :
    layer (n+1) 0 = (layer n 0).image (List.cons false) := by
  ext w
  cases w with
  | nil => simp [Finset.mem_image]
  | cons b w => cases b <;> simp [Finset.mem_image]

lemma layer_next (n k : ℕ) :
    layer (n+1) (k+1) =
      (layer n (k+1)).image (List.cons false) ∪
      (layer n k).image (List.cons true) := by
  ext w
  cases w with
  | nil => simp [Finset.mem_image]
  | cons b w => cases b <;> simp [Finset.mem_image]

lemma layer_card (n k : ℕ) : (layer n k).card = n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [layer, words]
  | succ n ih =>
    cases k with
    | zero =>
      rw [layer_first, Finset.card_image_of_injective _ (cons_inj _), ih]
      simp
    | succ k =>
      rw [layer_next, Finset.card_union_of_disjoint (images_disjoint _ _),
        Finset.card_image_of_injective _ (cons_inj _),
        Finset.card_image_of_injective _ (cons_inj _), ih, ih,
        Nat.choose_succ_succ]
      exact Nat.add_comm _ _

def fiber (a X n : ℕ) (w : Word) : Finset ℕ :=
  (interval a X).filter fun x => bits n x = w

@[simp] lemma mem_interval {a X x : ℕ} :
    x ∈ interval a X ↔ a ≤ x ∧ x < a+X := by simp [interval]

@[simp] lemma card_interval (a X : ℕ) : (interval a X).card = X := by
  simp [interval, Nat.card_Ico]

@[simp] lemma mem_fiber {a X n x : ℕ} {w : Word} :
    x ∈ fiber a X n w ↔ x ∈ interval a X ∧ bits n x = w :=
  Finset.mem_filter

lemma period_inj (a n : ℕ) :
    Set.InjOn (bits n) (↑(interval a (2^n)) : Set ℕ) := by
  intro x hx y hy hxy
  obtain ⟨hx₁, hx₂⟩ := mem_interval.mp hx
  obtain ⟨hy₁, hy₂⟩ := mem_interval.mp hy
  apply (code_modEq hxy).eq_of_abs_lt
  rw [abs_lt]
  constructor <;> omega

lemma period_image (a n : ℕ) :
    (interval a (2^n)).image (bits n) = words n := by
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    simp
  · rw [Finset.card_image_of_injOn (period_inj _ _), card_interval, card_words] <;> exact le_rfl

lemma period_fiber (a n : ℕ) {w : Word} (hw : w.length = n) :
    (fiber a (2^n) n w).card = 1 := by
  have h : w ∈ (interval a (2^n)).image (bits n) := by
    rw [period_image]; exact mem_words.mpr hw
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
  apply Finset.card_eq_one.mpr
  refine ⟨x, ?_⟩
  ext y
  rw [mem_fiber, Finset.mem_singleton]
  constructor
  · rintro ⟨hy, hy'⟩
    exact period_inj a n hy hx (hy'.trans he.symm)
  · rintro rfl; exact ⟨hx, he⟩

lemma fiber_mono (a n : ℕ) (w : Word) {X Y : ℕ} (h : X ≤ Y) :
    fiber a X n w ⊆ fiber a Y n w := by
  intro x hx
  simp only [mem_fiber, mem_interval] at hx ⊢
  exact ⟨⟨hx.1.1, by have := hx.1.2; omega⟩, hx.2⟩

lemma fiber_add (a X Y n : ℕ) (w : Word) :
    (fiber a (X+Y) n w).card = (fiber a X n w).card + (fiber (a+X) Y n w).card := by
  have he : fiber a (X+Y) n w = fiber a X n w ∪ fiber (a+X) Y n w := by
    ext i
    simp only [Finset.mem_union, mem_fiber, mem_interval]
    by_cases hi : i < a+X
    · constructor
      · intro h; exact Or.inl ⟨⟨h.1.1, hi⟩,h.2⟩
      · rintro (h|h)
        · exact ⟨⟨h.1.1, by omega⟩, h.2⟩
        · have := h.1.1; omega
    · constructor
      · intro h; exact Or.inr ⟨⟨by omega, by have := h.1.2; omega⟩, h.2⟩
      · rintro (h|h)
        · have := h.1.2; omega
        · exact ⟨⟨by have := h.1.1; omega, by have := h.1.2; omega⟩, h.2⟩
  rw [he]
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact (not_lt_of_ge (mem_interval.mp (mem_fiber.mp hy).1).1)
    (mem_interval.mp (mem_fiber.mp hx).1).2

lemma fiber_multiple (a n j : ℕ) {w : Word} (hw : w.length = n) :
    (fiber a (2^n*j) n w).card = j := by
  induction j with
  | zero => simp [fiber, interval]
  | succ j ih =>
    rw [Nat.mul_succ, fiber_add, ih, period_fiber _ _ hw]

/-- A whole period contains exactly one copy of each word. -/
lemma fiber_bounds (a X n : ℕ) {w : Word} (hw : w.length = n) :
    2^n * (fiber a X n w).card ≤ X + 2^n ∧
    (2^n ≤ X → X ≤ 2 * 2^n * (fiber a X n w).card) := by
  let d := 2^n
  have hpos : 0 < d := by unfold d; positivity
  have hlo := Nat.mul_div_le X d
  have hhi := Nat.lt_mul_div_succ X hpos
  have h₁ := Finset.card_le_card (fiber_mono a n w hlo)
  have h₂ := Finset.card_le_card (fiber_mono a n w hhi.le)
  change (fiber a (2^n * (X/d)) n w).card ≤ _ at h₁
  change _ ≤ (fiber a (2^n * (X/d+1)) n w).card at h₂
  rw [fiber_multiple _ _ _ hw] at h₁ h₂
  change d * (fiber a X n w).card ≤ X + d ∧ (d ≤ X → X ≤ 2 * d * (fiber a X n w).card)
  constructor
  · calc
      _ ≤ d * (X/d+1) := Nat.mul_le_mul_left d h₂
      _ ≤ X + d := by rw [Nat.mul_succ]; exact Nat.add_le_add_right hlo _
  · intro h
    have hq : 1 ≤ X / d := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using h)
    calc
      X ≤ d * (X/d+1) := hhi.le
      _ ≤ d * (2 * (fiber a X n w).card) := Nat.mul_le_mul_left d (by omega)
      _ = _ := by ring

/-! ## The change of weights in the first proof -/

def theta : ℝ := Real.log 3 / Real.log 2
def p : ℝ := 1 / theta
def q : ℝ := 1 - p
def bTilt : ℝ := Real.log (p / (2 * q^2)) / (1 + theta)
def R : ℝ := Real.exp ((Real.log (q/p) - theta * Real.log (2*q)) / (1+theta))

lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
lemma theta_log : theta * Real.log 2 = Real.log 3 :=
  div_mul_cancel₀ _ log2_pos.ne'

lemma horizon_formula {X : ℕ} (hX : 0 < X) :
    horizon X = ⌈Real.logb 2 (X:ℝ)⌉₊ := by
  have hh (n : ℕ) : horizon X ≤ n ↔ ⌈Real.logb 2 (X:ℝ)⌉₊ ≤ n := by
    rw [horizon, Nat.clog_le_iff_le_pow (by decide : 1 < (2:ℕ)),
      Nat.ceil_le, Real.logb, div_le_iff₀ log2_pos, ← Real.log_pow]
    have hp : 0 < (X:ℝ) := by exact_mod_cast hX
    rw [Real.log_le_log_iff hp (by positivity)]
    norm_cast
  exact le_antisymm ((hh _).mpr le_rfl) ((hh _).mp le_rfl)

lemma theta_bounds : 3/2 < theta ∧ theta < 2 := by
  have h₁ : Real.log ((2:ℝ)^3) < Real.log ((3:ℝ)^2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h₂ : Real.log 3 < Real.log ((2:ℝ)^2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h₁
  rw [Real.log_pow] at h₂
  norm_num at h₁ h₂
  unfold theta
  constructor
  · apply (lt_div_iff₀ log2_pos).mpr; linarith
  · apply (div_lt_iff₀ log2_pos).mpr; linarith

lemma theta_pos : 0 < theta := by linarith [theta_bounds.1]

lemma ptheta : p * theta = 1 := div_mul_cancel₀ _ theta_pos.ne'
lemma pq : p + q = 1 := by unfold q; ring

lemma p_bounds : 1/2 < p ∧ p < 1 := by
  unfold p
  constructor
  · exact (lt_div_iff₀ theta_pos).mpr (by linarith [theta_bounds.2])
  · exact (div_lt_iff₀ theta_pos).mpr (by linarith [theta_bounds.1])

lemma p_pos : 0 < p := by linarith [p_bounds.1]
lemma q_pos : 0 < q := by linarith [pq, p_bounds.2]
lemma q_lt_half : q < 1/2 := by linarith [pq, p_bounds.1]
lemma q_lt_one : q < 1 := by linarith [q_lt_half]
lemma b_pos : 0 < bTilt := by
  have h : 2 * q ^ 2 < p := by
    have hq2 := pow_lt_pow_left₀ q_lt_half q_pos.le (by decide : (2:ℕ) ≠ 0)
    linarith [p_bounds.1]
  have hq := q_pos
  exact div_pos (Real.log_pos ((one_lt_div (show 0 < 2*q^2 by positivity)).mpr h))
    (by linarith [theta_pos])

lemma R_pos : 0 < R := Real.exp_pos _

/-- R is the positive real power displayed in §1. -/
lemma R_formula :
    R = (q/p * ((2*q) ^ theta)⁻¹) ^ ((1:ℝ)/(1+theta)) := by
  have hq := q_pos
  have hp := p_pos
  have h : 0 < (q / p) * ((2*q) ^ theta)⁻¹ := by positivity
  rw [Real.rpow_def_of_pos h, Real.log_mul (by positivity) (by positivity),
    Real.log_inv, Real.rpow_def_of_pos (show 0 < 2*q by positivity), Real.log_exp]
  unfold R
  congr 1
  ring

lemma log_R :
    Real.log R = (Real.log q - Real.log p -
       theta * (Real.log 2 + Real.log q)) / (1+theta) := by
  rw [R, Real.log_exp, Real.log_div q_pos.ne' p_pos.ne',
    Real.log_mul (by norm_num) q_pos.ne']

lemma b_expand :
    bTilt = (Real.log p - (Real.log 2 + 2 * Real.log q)) / (1+theta) := by
  have := q_pos
  rw [bTilt, Real.log_div p_pos.ne' (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  norm_num

private lemma log_inj_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (he : Real.log x = Real.log y) : x = y :=
  Real.log_injOn_pos (show x ∈ Set.Ioi (0:ℝ) from hx)
    (show y ∈ Set.Ioi (0:ℝ) from hy) he

lemma tilt_zero : q * R * Real.exp bTilt = 1/2 := by
  have hR := R_pos
  have hq := q_pos
  have hθ : 1+theta ≠ 0 := by linarith [theta_pos]
  apply log_inj_pos (by positivity) (by norm_num)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul hq.ne' hR.ne', Real.log_exp, log_R, b_expand,
    Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0), Real.log_one]
  field_simp
  <;> ring

lemma tilt_one : p * R^2 * Real.exp (-bTilt*(theta-1)) = 1/2 := by
  have hR := R_pos
  have hp := p_pos
  have hθ : 1+theta ≠ 0 := by linarith [theta_pos]
  apply log_inj_pos (by positivity) (by norm_num)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul hp.ne' (by positivity), Real.log_exp,
    Real.log_pow R 2, log_R, b_expand,
    Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0), Real.log_one]
  norm_num
  field_simp
  <;> ring

lemma R_lower : 1/2 < R := by
  have h : 0 < (1 : ℝ) + theta := by linarith [theta_pos]
  have hu : (1+theta) * Real.log R =
      Real.log q - Real.log p - theta * (Real.log 2 + Real.log q) := by
    rw [log_R]
    field_simp <;> ring
  by_contra! hc
  have he := Real.log_le_log R_pos hc
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at he
  have hn := mul_le_mul_of_nonneg_left he h.le
  have hq := Real.log_neg q_pos q_lt_one
  have hp := Real.log_neg p_pos p_bounds.2
  nlinarith [log2_pos, mul_neg_of_pos_of_neg (show 0 < theta-1 by
    linarith [theta_bounds.1]) hq]

lemma R_upper : R < 1 := by
  by_contra! hr
  have h1 := mul_le_mul_of_nonneg_right
    (show p ≤ p * R^2 from le_mul_of_one_le_right p_pos.le (one_le_pow₀ hr))
    (Real.exp_pos (-bTilt*(theta-1))).le
  have h0 := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right q_pos.le hr) (Real.exp_pos bTilt).le
  rw [tilt_one] at h1
  rw [tilt_zero] at h0
  have u := mul_lt_mul_of_pos_left (Real.add_one_lt_exp b_pos.ne') q_pos
  have v := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (-bTilt*(theta-1))) p_pos.le
  have hh : q = p * (theta-1) := by linarith [ptheta,pq]
  linarith [pq, congrArg (fun z : ℝ => z * bTilt) hh]

def height (w : Word) : ℝ := (ones w : ℝ) * theta - w.length
def mass (w : Word) : ℝ := p ^ ones w * q ^ zeros w

@[simp] lemma height_nil : height [] = 0 := by simp [height]
@[simp] lemma height_append (u v : Word) :
    height (u++v) = height u + height v := by
  simp only [height, ones_append, List.length_append, Nat.cast_add]
  ring

@[simp] lemma mass_nil : mass [] = 1 := by simp [mass]
@[simp] lemma mass_append (u v : Word) :
    mass (u++v) = mass u * mass v := by
  simp only [mass, ones_append, zeros_append, pow_add]
  ring

lemma mass_pos (w : Word) : 0 < mass w :=
  mul_pos (pow_pos p_pos _) (pow_pos q_pos _)

lemma log_height (w : Word) :
    height w * Real.log 2 =
      Real.log ((3:ℝ)^ones w) - Real.log ((2:ℝ)^w.length) := by
  rw [Real.log_pow,Real.log_pow,height,sub_mul,mul_assoc,theta_log]

lemma height_ne_zero {w : Word} (hw : w ≠ []) : height w ≠ 0 := by
  intro he
  have hl := log_height w
  rw [he, zero_mul] at hl
  have hp : (3:ℝ)^ones w = (2:ℝ)^w.length :=
    log_inj_pos (by positivity) (by positivity) (by linarith)
  have hp' : (3:ℕ)^ones w = 2^w.length := by exact_mod_cast hp
  have hc : Nat.Coprime (2^w.length) (3^ones w) :=
    (show Nat.Coprime 2 3 by decide).pow _ _
  have h2 := hc.eq_one_of_dvd (by rw [hp'] <;> exact dvd_refl _)
  have hL : 1 ≤ w.length := List.length_pos_iff.mpr hw
  have hh := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hL
  omega

/-- The local identities multiply to 2^(-n) = R^s exp(-bH) π. -/
lemma change_of_weight (w : Word) :
    (2:ℝ) ^ w.length * (R ^ cost w * Real.exp (-bTilt * height w) * mass w) = 1 := by
  induction w with
  | nil => simp
  | cons t w ih =>
    have hlen : (t::w).length = w.length + 1 := rfl
    rw [hlen,pow_succ,cost_cons,pow_add]
    rw [show height (t::w) = height [t] + height w from height_append [t] w,
        show mass (t::w) = mass [t] * mass w from mass_append [t] w,
        mul_add, Real.exp_add]
    have local_id : 2 * (R ^ ticks t * Real.exp (-bTilt * height [t]) * mass [t]) = 1 := by
      cases t with
      | false =>
        have hz : height [false] = -1 := by simp [height]
        have hm : mass [false] = q := by simp [mass]
        rw [hz, hm, show ticks false = 1 by rfl, pow_one, neg_mul_neg, mul_one]
        linarith [tilt_zero]
      | true =>
        have hz : height [true] = theta-1 := by simp [height]
        have hm : mass [true] = p := by simp [mass]
        rw [hz, hm, show ticks true = 2 by rfl]
        linarith [tilt_one]
    calc
      _ = ((2:ℝ) ^ w.length * (R ^ cost w * Real.exp (-bTilt * height w) * mass w)) *
        (2 * (R ^ ticks t * Real.exp (-bTilt * height [t]) * mass [t])) := by ring
      _ = 1 := by rw [ih, local_id, one_mul]

/-! ## Stopped words form a prefix code, with exactly the claimed total mass. -/

def cut : Word → ℕ → Word
  | [], _ => []
  | b :: tail, t => if t = 0 then [] else b :: cut tail (t - ticks b)

def stopped (t x : ℕ) : Word := cut (bits t x) t

lemma cut_prefix (w : Word) (t : ℕ) : ∃ z : Word, w = cut w t ++ z := by
  induction w generalizing t with
  | nil => exact ⟨[], rfl⟩
  | cons b w ih =>
    by_cases ht : t = 0
    · exact ⟨b :: w, by simp [cut, ht]⟩
    obtain ⟨z, hz⟩ := ih (t-ticks b)
    exact ⟨z, by simp only [cut, if_neg ht, List.cons_append]; exact congrArg (List.cons b) hz⟩

lemma cut_length_le (w : Word) (t : ℕ) : (cut w t).length ≤ w.length := by
  obtain ⟨z, hz⟩ := cut_prefix w t
  have h := congrArg List.length hz
  rw [List.length_append] at h
  omega

lemma cut_cost (w : Word) (t : ℕ) (ht : t ≤ cost w) :
    t ≤ cost (cut w t) ∧ cost (cut w t) ≤ t+1 := by
  induction w generalizing t with
  | nil => simp only [cut,cost_nil] at ht ⊢; omega
  | cons b w ih =>
    rw [cost_cons] at ht
    by_cases h : t = 0
    · simp [cut, h]
    have hz : 1 ≤ ticks b ∧ ticks b ≤ 2 := by cases b <;> decide
    have := ih (t-ticks b) (by omega)
    rw [cut, if_neg h, cost_cons]
    omega

lemma cut_tail (u v : Word) (t : ℕ) (ht : t ≤ cost u) :
    cut (u ++ v) t = cut u t := by
  induction u generalizing t with
  | nil =>
    have ht' : t = 0 := by rw [cost_nil] at ht; omega
    cases v <;> simp [cut,ht']
  | cons b u ih =>
    rw [cost_cons] at ht
    by_cases ht₀ : t = 0
    · simp [ht₀,cut]
    · simp only [List.cons_append, cut, if_neg ht₀]
      exact congrArg (List.cons b) (ih (t - ticks b) (by omega))

lemma stopped_bounds (t x : ℕ) :
    t ≤ cost (stopped t x) ∧ cost (stopped t x) ≤ t+1 ∧
    (stopped t x).length ≤ t ∧ t ≤ 2 * (stopped t x).length := by
  have h : t ≤ cost (bits t x) := by simpa using (cost_bounds (bits t x)).1
  have hc := cut_cost (bits t x) t h
  have hl := cut_length_le (bits t x) t
  rw [bits_length] at hl
  exact ⟨hc.1, hc.2, hl, hc.1.trans (cost_bounds _).2⟩

lemma stopped_trace (t x : ℕ) : bits (stopped t x).length x = stopped t x := by
  obtain ⟨z, hz⟩ := cut_prefix (bits t x) t
  change bits t x = stopped t x ++ z at hz
  have hlen : (stopped t x ++ z).length = t := by rw [← hz, bits_length]
  have hh : bits (stopped t x ++ z).length x = stopped t x ++ z := by
    rw [hlen]; exact hz
  exact (bits_split hh).1

lemma stopped_fixed (t x : ℕ) : cut (stopped t x) t = stopped t x := by
  obtain ⟨z, hz⟩ := cut_prefix (bits t x) t
  change bits t x = stopped t x ++ z at hz
  calc
    cut (stopped t x) t = cut (stopped t x ++ z) t :=
      (cut_tail _ z _ (stopped_bounds t x).1).symm
    _ = stopped t x := by rw [← hz] <;> rfl

lemma sum_mass_words (n : ℕ) : (∑ w ∈ words n, mass w) = 1 := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have f₀ : ∀ w : Word, mass (false::w) = q * mass w := by
      intro w
      change mass ([false] ++ w) = _
      rw [mass_append, show mass [false] = q by simp [mass]]
    have f₁ : ∀ w : Word, mass (true::w) = p * mass w := by
      intro w
      change mass ([true] ++ w) = _
      rw [mass_append, show mass [true] = p by simp [mass]]
    rw [words, Finset.sum_union (images_disjoint _ _),
      Finset.sum_image (cons_inj false).injOn, Finset.sum_image (cons_inj true).injOn]
    simp only [f₀, f₁, ← Finset.mul_sum, ih, mul_one]
    exact (add_comm q p).trans pq

lemma sum_words_split (i j : ℕ) (f : Word → ℝ) :
    (∑ w ∈ words (i+j), f w) = ∑ u ∈ words i, ∑ v ∈ words j, f (u ++ v) := by
  let join : Word × Word → Word := fun x => x.1 ++ x.2
  have he : words (i+j) = ((words i) ×ˢ (words j)).image join := by
    ext w
    constructor
    · intro hw
      have h := mem_words.mp hw
      refine Finset.mem_image.mpr ⟨(w.take i, w.drop i), ?_, List.take_append_drop _ _⟩
      apply Finset.mem_product.mpr
      simp [h, Nat.min_eq_left (Nat.le_add_right i j)]
    · intro hw
      obtain ⟨⟨u,v⟩, h, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp h
      exact mem_words.mpr (by simp [join, mem_words.mp hu, mem_words.mp hv])
  have inj : Set.InjOn join (↑(words i ×ˢ words j) : Set (Word × Word)) := by
    rintro ⟨u,v⟩ hu ⟨a,b⟩ ha heq
    have h₁ : u.length = i := mem_words.mp (Finset.mem_product.mp hu).1
    have h₂ : a.length = i := mem_words.mp (Finset.mem_product.mp ha).1
    change u ++ v = a ++ b at heq
    rcases List.append_inj heq (h₁.trans h₂.symm) with ⟨rfl,rfl⟩
    rfl
  rw [he, Finset.sum_image inj, Finset.sum_product]
  <;> rfl

lemma extensions (t : ℕ) (u : Word) (hu : u.length ≤ t)
    (hc : t ≤ cost u) (hf : cut u t = u) :
    ((words t).filter (fun w => cut w t = u)) =
      (words (t - u.length)).image (fun v => u ++ v) := by
  ext w
  constructor
  · intro hw
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hw
    obtain ⟨z,hz⟩ := cut_prefix w t
    rw [h₂] at hz
    refine Finset.mem_image.mpr ⟨z,mem_words.mpr ?_,hz.symm⟩
    have h₃ := mem_words.mp h₁
    have h₄ := congrArg List.length hz
    rw [List.length_append] at h₄
    omega
  · intro hw
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    apply Finset.mem_filter.mpr
    exact ⟨mem_words.mpr (by rw [List.length_append,mem_words.mp hz]; omega),
      (cut_tail _ _ _ hc).trans hf⟩

lemma stop_cylinder_mass (t x : ℕ) :
    (∑ w ∈ words t with cut w t = stopped t x, mass w) = mass (stopped t x) := by
  have h := stopped_bounds t x
  rw [extensions t _ h.2.2.1 h.1 (stopped_fixed t x)]
  have hj : Function.Injective (fun z : Word => stopped t x ++ z) :=
    fun _ _ he => List.append_cancel_left he
  rw [Finset.sum_image hj.injOn]
  simp only [mass_append, ← Finset.mul_sum, sum_mass_words, mul_one]

/-- Kraft identity, with an explicit partition by the stopped prefix. -/
lemma stop_mass (t : ℕ) (E : Finset ℕ) :
    (∑ w ∈ E.image (stopped t), mass w) =
      ∑ z ∈ words t with cut z t ∈ E.image (stopped t), mass z := by
  rw [← Finset.sum_fiberwise_eq_sum_filter (words t) (E.image (stopped t))
    (fun z => cut z t) mass]
  refine Finset.sum_congr rfl ?_
  intro w hw
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
  exact (stop_cylinder_mass t x).symm

/-! ## The target block 1 followed by k−1 zeros and its exact avoidance weight -/

def needle (k : ℕ) : Word := true :: List.replicate (k-1) false

lemma needle_len {k : ℕ} (hk : 0 < k) : (needle k).length = k := by
  simp only [needle, List.length_cons, List.length_replicate]
  omega

def hitWeight (k : ℕ) : ℝ := p * q^(k-1)

lemma mass_needle (k : ℕ) : mass (needle k) = hitWeight k := by
  simp [mass, needle, ones, zeros, List.count_cons, List.count_replicate, hitWeight]

lemma hitWeight_pos (k : ℕ) : 0 < hitWeight k :=
  mul_pos p_pos (pow_pos q_pos _)

lemma hitWeight_lt_one (k : ℕ) : hitWeight k < 1 := by
  have h : q^(k-1) ≤ 1 := pow_le_one₀ q_pos.le q_lt_one.le
  exact (mul_le_of_le_one_right p_pos.le h).trans_lt p_bounds.2

/-- The first m disjoint k-bit blocks all miss the designated string. -/
def avoids (k : ℕ) : ℕ → Word → Prop
  | 0, _ => True
  | j+1, w => w.take k ≠ needle k ∧ avoids k j (w.drop k)

def avoidWeight (k m n : ℕ) : ℝ :=
  ∑ w ∈ words n, if avoids k m w then mass w else 0

lemma one_block_weight {k : ℕ} (hk : 0 < k) :
    (∑ w ∈ words k, if w = needle k then (0:ℝ) else mass w) = 1 - hitWeight k := by
  have hmem : needle k ∈ words k := mem_words.mpr (needle_len hk)
  have h : (∑ w ∈ words k, if w = needle k then (0:ℝ) else mass w) =
      ∑ w ∈ (words k).erase (needle k), mass w := by
    rw [← Finset.sum_erase_add _ _ hmem]
    simp only [if_pos rfl, add_zero]
    refine Finset.sum_congr rfl ?_
    intro w hw
    exact if_neg (Finset.mem_erase.mp hw).1
  rw [h]
  have hs := Finset.sum_erase_add (words k) mass hmem
  rw [mass_needle, sum_mass_words] at hs
  linarith

lemma avoidWeight_succ {k : ℕ} (hk : 0 < k) (m n : ℕ) :
    avoidWeight k (m+1) (k+n) = (1-hitWeight k) * avoidWeight k m n := by
  unfold avoidWeight
  rw [sum_words_split, ← one_block_weight hk, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro u hu
  have hlen := mem_words.mp hu
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro v _
  have ht : (u++v).take k = u := by rw [← hlen, List.take_left]
  have hd : (u++v).drop k = v := by rw [← hlen, List.drop_left]
  simp only [avoids, ht, hd, mass_append]
  by_cases he : u = needle k
  · simp [he]
  · by_cases hv : avoids k m v <;> simp [he, hv]

lemma avoidWeight_exact {k : ℕ} (hk : 0 < k) (m n : ℕ) (hm : m*k ≤ n) :
    avoidWeight k m n = (1-hitWeight k)^m := by
  induction m generalizing n with
  | zero =>
    simp [avoidWeight, avoids, sum_mass_words]
  | succ m ih =>
    rw [Nat.succ_mul] at hm
    have hn : n = k+(n-k) := by omega
    rw [hn, avoidWeight_succ hk, ih (n-k) (by omega), pow_succ']

lemma avoids_failure {k : ℕ} (hk : 0 < k) (m : ℕ) (w : Word)
    (hlen : m*k ≤ w.length) (h : ¬ avoids k m w) :
    ∃ u v : Word, w = (u ++ needle k) ++ v ∧ u.length + k ≤ m*k := by
  induction m generalizing w with
  | zero => exact False.elim (h trivial)
  | succ m ih =>
    rw [Nat.succ_mul] at hlen ⊢
    by_cases e : w.take k = needle k
    · refine ⟨[], w.drop k, ?_, ?_⟩
      · rw [List.nil_append, ← e, List.take_append_drop]
      · simp
    · have hfail : ¬ avoids k m (w.drop k) := fun hg => h ⟨e,hg⟩
      obtain ⟨u,v,hu,hl⟩ := ih (w.drop k) (by rw [List.length_drop]; omega) hfail
      refine ⟨w.take k ++ u, v, ?_, ?_⟩
      · calc
          w = w.take k ++ w.drop k := (List.take_append_drop _ _).symm
          _ = _ := by rw [hu]; simp only [List.append_assoc]
      · rw [List.length_append, List.length_take]
        omega

lemma read_prefix {n r x : ℕ} (h : r ≤ n) :
    (bits n x).take r = bits r x := by
  have hn : n = r + (n-r) := by omega
  rw [hn, bits_add]
  have htk := List.take_left (l₁ := bits r x) (l₂ := bits (n-r) (T^[r] x))
  simpa only [bits_length] using htk

lemma even_run {x r : ℕ} (h : bits r x = List.replicate r false) : 2^r ∣ x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [bits,List.replicate_succ] at h
    obtain ⟨hb,hw⟩ := List.cons.inj h
    have hd := ih hw
    rw [pow_succ']
    simpa only [(when_zero hb).2.1] using mul_dvd_mul_left 2 hd

lemma hit_after_prefix {t k x : ℕ} (hk : 0 < k) (u : Word)
    (hs : 2*(u.length+k) ≤ t)
    (h : bits (u ++ needle k).length x = u ++ needle k) : Hit k t x := by
  obtain ⟨hu, hpat⟩ := bits_split h
  let y := T^[u.length] x
  have hsuf : bits (k-1+1) y = true :: List.replicate (k-1) false := by
    simpa only [needle,List.length_cons,List.length_replicate] using hpat
  rw [bits] at hsuf
  obtain ⟨hb, hz⟩ := List.cons.inj hsuf
  have hd : 2^(k-1) ∣ T y := even_run hz
  have hc : C y = 2*T y := ((when_one hb).2.2).trans (when_one hb).2.1.symm
  have ht : C^[cost u] x = y := by
    simpa only [hu] using cost_clock u.length x
  refine ⟨cost u + 1, by have := (cost_bounds u).2; omega, ?_⟩
  rw [Function.iterate_succ_apply', ht, hc]
  have e : 2^k = (2:ℕ) * 2^(k-1) := by
    conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ']
  rw [e]
  exact mul_dvd_mul_left 2 hd

def blocks (t k : ℕ) := (t/2)/k

lemma blocks_le (t k : ℕ) : blocks t k * k ≤ t/2 := Nat.div_mul_le_self _ _

lemma avoids_extension {x t k : ℕ} (hk : 0 < k) (hn : ¬ Hit k t x)
    {w : Word} (hw : w.length = t) (he : cut w t = stopped t x) :
    avoids k (blocks t k) w := by
  by_contra h
  have hm := blocks_le t k
  obtain ⟨u,v,hu,hbound⟩ := avoids_failure hk _ w (by omega) h
  apply hn
  refine hit_after_prefix hk u (by omega) ?_
  let z := u ++ needle k
  have h0 : z.length = u.length + k := by simp only [z, List.length_append, needle_len hk]
  have hh := (stopped_bounds t x).2.2.2
  have hz : z.length ≤ (stopped t x).length := by omega
  obtain ⟨v',hv⟩ := cut_prefix w t
  rw [he] at hv
  have hx : w.take z.length = z := by rw [hu]; exact List.take_left
  rw [hv, List.take_append_of_le_length hz] at hx
  change bits z.length x = z
  rw [← read_prefix hz, stopped_trace]
  exact hx

lemma stopped_avoid_bound {t k : ℕ} (hk : 0 < k) (E : Finset ℕ)
    (hE : ∀ x ∈ E, ¬ Hit k t x) :
    (∑ w ∈ E.image (stopped t), mass w) ≤ (1-hitWeight k)^(blocks t k) := by
  rw [stop_mass, ← avoidWeight_exact hk (blocks t k) t (by have := blocks_le t k; omega)]
  unfold avoidWeight
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum ?_
  intro w hw
  by_cases e : cut w t ∈ E.image (stopped t)
  · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp e
    have ha := avoids_extension hk (hE x hx) (mem_words.mp hw) he.symm
    rw [if_pos e,if_pos ha] <;> exact le_rfl
  · rw [if_neg e]
    split
    · exact (mass_pos w).le
    · exact le_rfl

/-! ## The cut after the minimum and the lower-bound cylinders -/

def Rising (w : Word) : Prop :=
  ∀ u v : Word, w = u ++ v → 0 ≤ height u

lemma Rising.strict {w : Word} (h : Rising w) (u v : Word) (hu : u ≠ [])
    (he : w = u ++ v) : 0 < height u :=
  lt_of_le_of_ne (h u v he) (Ne.symm (height_ne_zero hu))

def turn (w : Word) (i : ℕ) := w.drop i ++ w.take i

def risingLayer (n K : ℕ) : Finset Word := (layer n K).filter Rising

lemma minimum_cut (w : Word) :
    ∃ a b : Word, w = a ++ b ∧
      ∀ u v : Word, w = u ++ v → height a ≤ height u := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image (Finset.range (w.length+1))
    (fun j => height (w.take j)) (by exact ⟨0, Finset.mem_range.mpr (by omega)⟩)
  refine ⟨w.take i,w.drop i,(List.take_append_drop i w).symm, ?_⟩
  intro u v he
  have hm := hi u.length (Finset.mem_range.mpr (by rw [he,List.length_append]; omega))
  have ht : w.take u.length = u := by rw [he, List.take_left]
  simpa only [ht] using hm

lemma rising_rotation (w : Word) (hh : 0 < height w) :
    ∃ a b : Word, w = a ++ b ∧ Rising (b ++ a) := by
  obtain ⟨a,b,hcut,hmin⟩ := minimum_cut w
  refine ⟨a,b,hcut, ?_⟩
  intro u v h
  rcases List.append_eq_append_iff.mp h with ⟨r,hu,ha⟩ | ⟨r,hb,hv⟩
  · have hp := hmin r (v++b) (by rw [hcut,ha,List.append_assoc])
    rw [hcut,height_append] at hh
    rw [hu,height_append]
    linarith
  · have hp := hmin (a++u) r (by rw [hcut,hb,List.append_assoc])
    rw [height_append] at hp
    linarith

/-- Reversing a cut: an n-letter output has at most n possible inputs. -/
lemma undo_rotation (a b : Word) (h : 0 < (a++b).length) :
    ∃ i : ℕ, i < (a++b).length ∧ turn (b++a) i = a++b := by
  by_cases ha : a = []
  · exact ⟨0, h, by simp [ha,turn]⟩
  have hap : 0 < a.length := List.length_pos_iff.mpr ha
  refine ⟨b.length, by rw [List.length_append]; omega, ?_⟩
  rw [turn,List.drop_left,List.take_left]

lemma rotation_count {n K : ℕ} (hn : 0 < n) (hH : 0 < (K:ℝ) * theta - n) :
    n.choose K ≤ n * (risingLayer n K).card := by
  let f : ℕ × Word → Word := fun x => turn x.2 x.1
  have hs : layer n K ⊆ ((Finset.range n) ×ˢ risingLayer n K).image f := by
    intro w hw
    obtain ⟨hl,ho⟩ := mem_layer.mp hw
    have hp : 0 < height w := by simpa only [height,hl,ho] using hH
    obtain ⟨a,b,he,hr⟩ := rising_rotation w hp
    rw [he] at hl ho ⊢
    obtain ⟨i,hi,he'⟩ := undo_rotation a b (by rw [hl]; exact hn)
    have hc : (b++a).length = n := by
      simpa only [List.length_append,Nat.add_comm] using hl
    have h₁ : ones (b++a) = K := by
      simpa only [ones_append,Nat.add_comm] using ho
    refine Finset.mem_image.mpr ⟨(i,b++a), ?_,he'⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (hi.trans_eq hl),
       Finset.mem_filter.mpr ⟨mem_layer.mpr ⟨hc,h₁⟩,hr⟩⟩
  calc
    n.choose K = (layer n K).card := (layer_card _ _).symm
    _ ≤ _ := Finset.card_le_card hs
    _ ≤ ((Finset.range n) ×ˢ risingLayer n K).card := Finset.card_image_le
    _ = _ := by rw [Finset.card_product,Finset.card_range]

lemma linear_lower (x i : ℕ) (hh : 0 ≤ height (bits i x)) :
    x ≤ T^[i] x := by
  have hl := mul_nonneg hh log2_pos.le
  rw [log_height,bits_length] at hl
  have hpow : (2:ℝ)^i ≤ (3:ℝ)^ones (bits i x) :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mp (by linarith)
  have hnat : 2^i ≤ (3:ℕ)^ones (bits i x) := by exact_mod_cast hpow
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (2:ℕ)^i by positivity)
  rw [affine]
  exact (Nat.mul_le_mul_right _ hnat).trans (Nat.le_add_right _ _)

lemma fill_gaps (x y n : ℕ) (h : ∀ i ≤ n, x ≤ T^[i] y) :
    ∀ j ≤ cost (bits n y), x ≤ C^[j] y := by
  induction n generalizing y with
  | zero =>
    intro j hj
    have h0 : j = 0 := by simpa [bits] using hj
    subst j; exact h 0 le_rfl
  | succ n ih =>
    intro j hj
    have hx : x ≤ y := h 0 (Nat.zero_le _)
    rw [bits,cost_cons] at hj
    by_cases hj' : j < ticks (bit y)
    · cases hb : bit y with
      | false =>
        rw [hb] at hj'
        have : j = 0 := by change j < 1 at hj'; omega
        subst j; exact hx
      | true =>
        rw [hb] at hj'
        change j < 2 at hj'
        rcases (show j = 0 ∨ j = 1 by omega) with h0 | h1
        · subst j; exact hx
        · subst j; change x ≤ C y
          rw [(when_one hb).2.2]; omega
    · have ht : ∀ i ≤ n, x ≤ T^[i] (T y) := by
        intro i hi
        rw [← Function.iterate_succ_apply]
        exact h _ (by omega)
      have e : j = (j-ticks (bit y)) + ticks (bit y) := by omega
      rw [e,Function.iterate_add_apply,clocks]
      exact ih _ ht _ (by omega)

lemma rising_survives {t n x : ℕ} (hc : cost (bits n x) = t)
    (hr : Rising (bits n x)) : NoDrop t x := by
  have h : ∀ i ≤ n, x ≤ T^[i] x := by
    intro i hi
    apply linear_lower
    exact hr (bits i x) ((bits n x).drop i) (by
      rw [← read_prefix (x:=x) hi, List.take_append_drop])
  unfold NoDrop
  rw [← hc]
  exact fill_gaps x x n h

/-- Elementary disintegration of a finite counting measure. -/
lemma sum_fibers {α β : Type} [DecidableEq β] (s : Finset α) (f : α → β)
    (u : Finset β) :
    (∑ y ∈ u, (s.filter (fun x => f x = y)).card) =
    (s.filter (fun x => f x ∈ u)).card := by
  simpa using Finset.sum_fiberwise_eq_sum_filter s u f (fun _ => (1:ℕ))

lemma sum_image_fibers {α β : Type} [DecidableEq β] (s : Finset α) (f : α → β) :
    (∑ y ∈ s.image f, (s.filter (fun x => f x = y)).card) = s.card := by
  rw [sum_fibers]
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.1, fun h => ⟨h,Finset.mem_image_of_mem _ h⟩⟩

lemma lower_cylinders (a X n K : ℕ) (hs : 2^n ≤ X) :
    (risingLayer n K).card * X ≤
      2 * 2^n * (survivors a X (n+K)).card := by
  let G := risingLayer n K
  have hsub : (interval a X).filter (fun x => bits n x ∈ G) ⊆ survivors a X (n+K) := by
    intro x hx
    obtain ⟨hx,hg⟩ := Finset.mem_filter.mp hx
    obtain ⟨hl,hr⟩ := Finset.mem_filter.mp hg
    refine Finset.mem_filter.mpr ⟨hx,rising_survives ?_ hr⟩
    rw [cost,bits_length,(mem_layer.mp hl).2]
  calc
    _ = ∑ _w ∈ G, X := by simp [G]
    _ ≤ ∑ w ∈ G, (2 * 2^n) * (fiber a X n w).card := by
      apply Finset.sum_le_sum
      intro w hw
      have hl := (mem_layer.mp (Finset.mem_filter.mp hw).1).1
      exact (fiber_bounds a X n hl).2 hs
    _ = 2 * 2^n * ((interval a X).filter (fun x => bits n x ∈ G)).card := by
      rw [← Finset.mul_sum]
      exact congrArg (fun j : ℕ => 2 * 2^n * j) (sum_fibers (interval a X) (bits n) G)
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)

/-! ## Stirling's estimate at the rounded centre K = ⌈t/(1+θ)⌉ -/

private lemma log_fact {n : ℕ} (hn : 0 < n) :
    Real.log (n.factorial : ℝ) =
      Real.log (Stirling.stirlingSeq n) +
      (Real.log 2 + Real.log (n:ℝ))/2 + (n:ℝ) * (Real.log (n:ℝ)-1) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Stirling.log_stirlingSeq_formula, Real.log_mul (by norm_num) hn'.ne',
    Real.log_div hn'.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

private lemma log_factorials (n k : ℕ) (hk : k ≤ n) :
    Real.log (n.factorial : ℝ) =
      Real.log (n.choose k : ℝ) + Real.log (k.factorial : ℝ) +
        Real.log ((n-k).factorial : ℝ) := by
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hg : 0 < ((n-k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n-k)
  have e : (n.factorial : ℝ) =
      (n.choose k : ℝ) * (k.factorial : ℝ) * ((n-k).factorial : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk).symm
  rw [e, Real.log_mul (mul_pos hc hf).ne' hg.ne', Real.log_mul hc.ne' hf.ne']

private lemma log_stirling_upper {n : ℕ} (hn : 0 < n) :
    Real.log (Stirling.stirlingSeq n) ≤ Real.log (Stirling.stirlingSeq 1) := by
  cases n with
  | zero => omega
  | succ j => exact Stirling.log_stirlingSeq'_antitone (Nat.zero_le j)

private lemma log_gap (n k : ℝ) (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n)
    (hc : k ≤ n*p + 2) :
    k * Real.log k ≤ k * (Real.log n + Real.log p) + 4 := by
  have hp := p_pos
  have hnp := mul_pos hn hp
  have h := Real.log_le_sub_one_of_pos (div_pos hk hnp)
  rw [Real.log_div hk.ne' hnp.ne', Real.log_mul hn.ne' hp.ne'] at h
  have h₁ : k / (n*p) - 1 ≤ 2 / (n*p) := by
    apply (sub_le_iff_le_add).mpr
    field_simp
    <;> linarith
  have h₂ : k * (2 / (n*p)) ≤ 4 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hnp).mpr
    linarith [mul_lt_mul_of_pos_left p_bounds.1 hn]
  linarith [mul_le_mul_of_nonneg_left (h.trans h₁) hk.le]

/-- The binomial weight is bounded below by a constant times 1/√n.
    We use the bounded logarithmic Stirling remainder from mathlib. -/
theorem stirling_window :
    ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, 0 < k → k < n →
      (n:ℝ)*p ≤ k → (k:ℝ) ≤ (n:ℝ)*p + 2 →
      c ≤ (n.choose k : ℝ) * (p^k * q^(n-k)) * Real.sqrt (n:ℝ) := by
  obtain ⟨L,hL⟩ := Stirling.log_stirlingSeq_bounded_by_constant
  let U := Real.log (Stirling.stirlingSeq 1)
  refine ⟨Real.exp (L-2*U-Real.log 2/2-4), Real.exp_pos _, ?_⟩
  intro n k hk hkn hlo hhi
  have hn : 0 < n := lt_trans hk hkn
  have hj : 0 < n-k := by omega
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hj' : 0 < ((n-k:ℕ):ℝ) := by exact_mod_cast hj
  have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn.le
  have hadd : (k:ℝ) + ((n-k:ℕ):ℝ) = n := by
    rw [Nat.cast_sub hkn.le]; ring
  have hjn' : ((n-k:ℕ):ℝ) ≤ n := by linarith
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  have hp := p_pos
  have hq := q_pos
  have hs : L ≤ Real.log (Stirling.stirlingSeq n) := by
    have e : n = n-1+1 := by omega
    rw [e]
    exact hL _
  have hkU : Real.log (Stirling.stirlingSeq k) ≤ U := log_stirling_upper hk
  have hjU : Real.log (Stirling.stirlingSeq (n-k)) ≤ U := log_stirling_upper hj
  have hg := log_gap n k hn' hk' hkn' hhi
  have hq' : ((n-k:ℕ):ℝ) ≤ (n:ℝ)*q := by
    unfold q
    linarith
  have hqlog := Real.log_le_log hj' hq'
  rw [Real.log_mul hn'.ne' hq.ne'] at hqlog
  have hfg := mul_le_mul_of_nonneg_left hqlog hj'.le
  have h₁ := Real.log_le_log hk' hkn'
  have h₂ := Real.log_le_log hj' hjn'
  have hbal := congrArg (fun v : ℝ => v * Real.log (n:ℝ)) hadd
  have ht := log_factorials n k hkn.le
  rw [log_fact hn,log_fact hk,log_fact hj] at ht
  have hpr := mul_pos (pow_pos hp k) (pow_pos hq (n-k))
  have hrt := Real.sqrt_pos.mpr hn'
  apply (Real.le_log_iff_exp_le (mul_pos (mul_pos hc hpr) hrt)).mp
  rw [Real.log_mul (mul_pos hc hpr).ne' hrt.ne',
    Real.log_mul hc.ne' hpr.ne',
    Real.log_mul (pow_pos hp k).ne' (pow_pos hq (n-k)).ne',
    Real.log_pow,Real.log_pow,Real.log_sqrt hn'.le]
  change ((k:ℝ)+((n-k:ℕ):ℝ))*Real.log (n:ℝ) = (n:ℝ)*Real.log (n:ℝ) at hbal
  linarith only [ht,hg,hfg,hbal,hadd,h₁,h₂,hs,hkU,hjU]

def centre (t : ℕ) : ℕ := ⌈(t:ℝ)/(1+theta)⌉₊

lemma centre_facts {t : ℕ} (ht : 10 ≤ t) :
    let k := centre t
    let n := t-k
    0 < k ∧ k < n ∧ n+k = t ∧
    0 ≤ (k:ℝ)*theta-n ∧ (k:ℝ)*theta-n < 1+theta ∧
    (n:ℝ)*p ≤ k ∧ (k:ℝ) ≤ (n:ℝ)*p+2 := by
  let k := centre t
  let n := t-k
  have ht' : 10 ≤ (t:ℝ) := by exact_mod_cast ht
  have hd : 0 < 1+theta := by linarith [theta_pos]
  have hf : 0 < (t:ℝ)/(1+theta) := div_pos (by linarith) hd
  have hk : 0 < k := Nat.ceil_pos.mpr hf
  have hl : (t:ℝ)/(1+theta) ≤ (k:ℝ) := Nat.le_ceil _
  have hu : (k:ℝ) < (t:ℝ)/(1+theta)+1 := Nat.ceil_lt_add_one hf.le
  have hhalf : (t:ℝ)/(1+theta) ≤ (t:ℝ)/2-1 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg (show 0 ≤ (t:ℝ)-2 by linarith)
      (show 0 ≤ theta-3/2 by linarith [theta_bounds.1])]
  have h2k : k+k < t := by
    have : (k:ℝ)+(k:ℝ) < t := by linarith
    exact_mod_cast this
  have hnk : n+k=t := by dsimp [n]; omega
  have hnk' : (n:ℝ)+(k:ℝ) = t := by exact_mod_cast hnk
  have hh : 0 ≤ (k:ℝ)*theta-n := by linarith [(div_le_iff₀ hd).mp hl]
  have hh' : (k:ℝ)*theta-n < 1+theta := by
    have hz : (k:ℝ)-1 < (t:ℝ)/(1+theta) := by linarith
    linarith [(lt_div_iff₀ hd).mp hz]
  have he : ((k:ℝ)*theta-n)*p = (k:ℝ)-(n:ℝ)*p := by
    rw [sub_mul,mul_assoc,mul_comm theta,ptheta,mul_one]
  refine ⟨hk,by change k < n; dsimp only [n]; omega,hnk,hh,hh',?_,?_⟩
  · change (n:ℝ)*p ≤ k
    linarith [mul_nonneg hh p_pos.le]
  · change (k:ℝ) ≤ (n:ℝ)*p+2
    linarith [mul_lt_mul_of_pos_right hh' p_pos, ptheta,p_bounds.2]

private def trialWord (n k : ℕ) : Word :=
  List.replicate k true ++ List.replicate (n-k) false

private lemma trial_facts {n k : ℕ} (hk : k ≤ n) :
    (trialWord n k).length = n ∧ ones (trialWord n k) = k ∧
      zeros (trialWord n k) = n-k := by
  simp [trialWord, ones, zeros, List.count_replicate, List.count_append]
  <;> omega

/-- Eq. (3), with the powers of t written as t * √t. -/
theorem denominator :
    ∃ A : ℝ, 0 < A ∧ ∀ a X t : ℕ, 10 ≤ t → t = horizon X →
      A * (X:ℝ) * R^t ≤ ((survivors a X t).card:ℝ) * t * Real.sqrt (t:ℝ) := by
  obtain ⟨c,hc,hbin⟩ := stirling_window
  refine ⟨c * Real.exp (-bTilt * (1+theta)) / 2, by positivity, ?_⟩
  intro a X t ht htX
  let k := centre t
  let n := t-k
  have hdata := centre_facts ht
  change 0 < k ∧ k < n ∧ n+k=t ∧ 0 ≤ (k:ℝ)*theta-n ∧
    (k:ℝ)*theta-n < 1+theta ∧ (n:ℝ)*p ≤ k ∧ (k:ℝ) ≤ (n:ℝ)*p+2 at hdata
  obtain ⟨hk,hkn,hs,hlo,hhi,hp₁,hp₂⟩ := hdata
  have hn : 0 < n := by omega
  have hX : 1 < X := by
    by_contra! hx
    have hh := Nat.clog_of_right_le_one hx 2
    unfold horizon at htX
    omega
  have hsmall : 2^n ≤ X := by
    have hpow := Nat.pow_pred_clog_lt_self (show 1 < (2:ℕ) by decide) hX
    unfold horizon at htX
    exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show n ≤ (Nat.clog 2 X).pred by omega)).trans hpow.le
  let w := trialWord n k
  obtain ⟨hl,ho,hz⟩ := trial_facts hkn.le
  have hheight : height w = (k:ℝ)*theta-n := by
    change height (trialWord n k) = _
    rw [height,hl,ho]
  have hw : w ≠ [] := by
    intro he
    have hlen : w.length = n := hl
    rw [he,List.length_nil] at hlen
    omega
  have hstrict : 0 < (k:ℝ)*theta-n := by
    have he : (k:ℝ)*theta-n ≠ 0 := by rw [← hheight]; exact height_ne_zero hw
    exact lt_of_le_of_ne hlo (Ne.symm he)
  have hrot := rotation_count hn hstrict
  have hcy := lower_cylinders a X n k hsmall
  rw [hs] at hcy
  have hcount : (n.choose k:ℝ) * (X:ℝ) ≤
      (n:ℝ) * (2 * (2:ℝ)^n * (survivors a X t).card) := by
    have hv : n.choose k * X ≤ n * (2 * 2^n * (survivors a X t).card) := by
      calc
        _ ≤ (n * (risingLayer n k).card) * X := Nat.mul_le_mul_right _ hrot
        _ = n * ((risingLayer n k).card * X) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hcy
    exact_mod_cast hv
  let P := p^k*q^(n-k)
  let E := Real.exp (-bTilt * (1+theta))
  have hR := R_pos
  have hπ : 0 < P := mul_pos (pow_pos p_pos _) (pow_pos q_pos _)
  have hE : 0 < E := Real.exp_pos _
  have hnt : (n:ℝ) ≤ t := by exact_mod_cast (show n ≤ t by omega)
  have h₁ : c ≤ (n.choose k:ℝ) * P * Real.sqrt (t:ℝ) := by
    have hnp : 0 ≤ (n.choose k:ℝ) * P := by positivity
    exact (hbin n k hk hkn hp₁ hp₂).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hnt) hnp)
  have h₂ : (2:ℝ)^n * (R^t * E * P) ≤ 1 := by
    have hw' := change_of_weight (trialWord n k)
    unfold mass cost at hw'
    rw [hl,ho,hz,hs] at hw'
    have he : E ≤ Real.exp (-bTilt * height (trialWord n k)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (show height w ≤ 1+theta from
        hheight.le.trans hhi.le) (neg_nonpos.mpr b_pos.le)
    calc
      _ ≤ (2:ℝ)^n * (R^t * Real.exp (-bTilt * height (trialWord n k)) * P) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (pow_pos hR _).le) hπ.le)
          (by positivity)
      _ = 1 := hw'
  change (c*E/2) * X * R^t ≤ ((survivors a X t).card:ℝ) * t * Real.sqrt (t:ℝ)
  calc
    _ ≤ ((n.choose k : ℝ) * P * Real.sqrt (t:ℝ) * E / 2) * X * R^t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hE.le) (by norm_num))
        (Nat.cast_nonneg X)) (pow_pos hR t).le
    _ = ((n.choose k:ℝ) * X) * (P * Real.sqrt (t:ℝ) * E * R^t / 2) := by ring
    _ ≤ ((n:ℝ) * (2 * (2:ℝ)^n * (survivors a X t).card)) *
         (P * Real.sqrt (t:ℝ) * E * R^t / 2) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = (n:ℝ) * ((survivors a X t).card:ℝ) * Real.sqrt (t:ℝ) *
         ((2:ℝ)^n * (R^t * E * P)) := by ring
    _ ≤ (n:ℝ) * ((survivors a X t).card:ℝ) * Real.sqrt (t:ℝ) * 1 :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ ≤ _ := by
      rw [mul_one, mul_comm (n:ℝ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnt (by positivity))
        (Real.sqrt_nonneg _)

/-! ## The +1 correction on the surviving sample -/

private lemma step_log_bound (t y : ℕ) (ht : 0 < t) (hy : t ≤ y) :
    Real.log (T y : ℝ) + Real.log 2 ≤
      Real.log (y:ℝ) + (if bit y then Real.log 3 else 0) + 1/(3*(t:ℝ)) := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hy' : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  have ht₁ : (t:ℝ) ≤ y := by exact_mod_cast hy
  cases h : bit y with
  | false =>
    have hT := (when_zero h).2.1
    have hT' : 0 < (T y:ℝ) := by exact_mod_cast (show 0 < T y by omega)
    have he : (T y:ℝ)*2 = y := by
      exact_mod_cast ((Nat.mul_comm (T y) 2).trans hT)
    rw [← Real.log_mul hT'.ne' (by norm_num), he]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    exact le_add_of_nonneg_right (by positivity)
  | true =>
    have hT := (when_one h).2.1
    have hT' : 0 < (T y:ℝ) := by exact_mod_cast (show 0 < T y by omega)
    have he : (T y:ℝ)*2 = 3*(y:ℝ)+1 := by
      exact_mod_cast ((Nat.mul_comm (T y) 2).trans hT)
    have h₀ : 0 < 3*(y:ℝ) := by positivity
    have hm : (3:ℝ)*y+1 = (3*y:ℝ)*(1+1/(3*y:ℝ)) := by field_simp <;> ring
    rw [← Real.log_mul hT'.ne' (by norm_num),he,hm,
        Real.log_mul h₀.ne' (by positivity), Real.log_mul (by norm_num) hy'.ne']
    simp only [↓reduceIte]
    have hlog := Real.log_le_sub_one_of_pos (show 0 < (1:ℝ)+1/(3*y:ℝ) by positivity)
    have hfrac := one_div_le_one_div_of_le (show 0 < 3*(t:ℝ) by positivity)
      (show 3*(t:ℝ) ≤ 3*(y:ℝ) by linarith)
    linarith

lemma log_steps (n t x : ℕ) (ht : 0 < t)
    (h : ∀ i < n, t ≤ T^[i] x) :
    Real.log ((T^[n] x : ℕ) : ℝ) + (n:ℝ)*Real.log 2 ≤
      Real.log (x:ℝ) + (ones (bits n x):ℝ)*Real.log 3 + (n:ℝ)*(1/(3*(t:ℝ))) := by
  induction n generalizing x with
  | zero => simp [bits]
  | succ n ih =>
    have hh : ∀ i < n, t ≤ T^[i] (T x) := by
      intro i hi
      rw [← Function.iterate_succ_apply]
      exact h _ (by omega)
    have hx : t ≤ x := h 0 (Nat.succ_pos _)
    have hstep := step_log_bound t x ht hx
    have hrest := ih (T x) hh
    rw [Function.iterate_succ_apply,bits]
    cases hb : bit x <;>
      simp only [hb,Bool.false_eq_true,↓reduceIte,ones_true,ones_false,
        Nat.cast_succ,Nat.cast_add,Nat.cast_one] at hstep ⊢ <;>
      linarith

/-- Prefix inputs are in the selected sample up to the last shortcut.
    The terminal shortcut may cost one additional halving. -/
lemma clock_inputs (x t n : ℕ) (hs : cost (bits n x) ≤ t+1)
    (hx : NoDrop t x) :
    (∀ i < n, x ≤ T^[i] x) ∧ x ≤ 2 * T^[n] x := by
  constructor
  · intro i hi
    let m := n-i
    have hm : n=i+m := by unfold m; omega
    have hw : bits n x = bits i x ++ bits m (T^[i] x) := by
      rw [← bits_add, ← hm]
    rw [hw,cost_append] at hs
    have he := (cost_bounds (bits m (T^[i] x))).1
    rw [bits_length] at he
    have htime : cost (bits i x) ≤ t := by omega
    rw [← cost_clock]
    exact hx _ htime
  · rw [← cost_clock]
    by_cases htime : cost (bits n x) ≤ t
    · have h' := hx _ htime
      omega
    · have he : cost (bits n x) = t+1 := by omega
      rw [he, Function.iterate_succ_apply']
      exact (hx t le_rfl).trans (ordinary_half _)

/-- This is H ≥ −2 from the last paragraph before (4).
    Only starts x ≥ t are charged here. -/
lemma surviving_height {x t : ℕ} (ht : 0 < t) (hx : t ≤ x)
    (hs : NoDrop t x) : -2 ≤ height (stopped t x) := by
  let n := (stopped t x).length
  have htrace : bits n x = stopped t x := stopped_trace t x
  have hb := stopped_bounds t x
  have htime : cost (bits n x) ≤ t+1 := by rw [htrace]; exact hb.2.1
  have hnt : n ≤ t := hb.2.2.1
  obtain ⟨hp,he⟩ := clock_inputs x t n htime hs
  have hl := log_steps n t x ht (fun i hi => hx.trans (hp i hi))
  rw [htrace] at hl
  have hx' : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hy' : 0 < ((T^[n] x : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < T^[n] x by omega)
  have hy : (x:ℝ) ≤ 2 * ((T^[n] x : ℕ):ℝ) := by exact_mod_cast he
  have hu := Real.log_le_log hx' hy
  rw [Real.log_mul (by norm_num) hy'.ne'] at hu
  have hcorr : (n:ℝ) * (1/(3*(t:ℝ))) ≤ (1:ℝ)/3 := by
    have hnt' : (n:ℝ) ≤ t := by exact_mod_cast hnt
    calc
      _ ≤ (t:ℝ) * (1/(3*(t:ℝ))) := mul_le_mul_of_nonneg_right hnt' (by positivity)
      _ = (1:ℝ)/3 := by field_simp <;> ring
  refine le_of_mul_le_mul_right ?_ log2_pos
  rw [log_height,Real.log_pow,Real.log_pow]
  change -2 * Real.log 2 ≤ (ones (stopped t x):ℝ) * Real.log 3 - (n:ℝ) * Real.log 2
  linarith [Real.log_two_gt_d9]

lemma horizon_bounds {X t : ℕ} (ht : 0 < t) (htX : t = horizon X) :
    X ≤ 2^t ∧ 2^t ≤ 2*X ∧ 0 < X := by
  have hx : 1 < X := by
    by_contra! hx
    unfold horizon at htX
    have := Nat.clog_of_right_le_one hx 2
    omega
  subst t
  unfold horizon at ht ⊢
  refine ⟨Nat.le_pow_clog (by decide : 1 < (2:ℕ)) X,?_,by omega⟩
  have hp := Nat.pow_pred_clog_lt_self (show 1 < (2:ℕ) by decide) hx
  have he : Nat.clog 2 X = (Nat.clog 2 X).pred + 1 := by omega
  conv_lhs => rw [he, pow_succ']
  exact Nat.mul_le_mul_left _ hp.le

/-! ## Numerator. A uniform counting comparison useful also in §1.1. -/

def price : ℝ := 3 * Real.exp (2*bTilt)

lemma price_pos : 0 < price := by unfold price; positivity

lemma affine_price {t : ℕ} {w : Word}
    (ht : t ≤ cost w) (hh : -2 ≤ height w) :
    R^cost w * Real.exp (-bTilt * height w) * mass w ≤
      R^t * Real.exp (2*bTilt) * mass w := by
  have hr := pow_le_pow_of_le_one R_pos.le R_upper.le ht
  have he : Real.exp (-bTilt * height w) ≤ Real.exp (2*bTilt) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hh b_pos.le]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hr he
    (Real.exp_pos _).le (pow_pos R_pos _).le) (mass_pos _).le

/-- |E| ≤ 3 exp(2b) X R^t times the Bernoulli mass of its stopped code. -/
lemma transfer_large (E : Finset ℕ) {a X t : ℕ} (ht : 0 < t)
    (htX : t = horizon X)
    (he : ∀ x ∈ E, x ∈ interval a X ∧ NoDrop t x ∧ t ≤ x) :
    (E.card:ℝ) ≤ price * X * R^t * ∑ w ∈ E.image (stopped t), mass w := by
  have hpow := (horizon_bounds ht htX).2.1
  have hR := R_pos
  have hsum : E.card =
      ∑ w ∈ E.image (stopped t), (E.filter (fun x => stopped t x = w)).card :=
    (sum_image_fibers E (stopped t)).symm
  rw [hsum,Nat.cast_sum,Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro w hw
  obtain ⟨x,hx,hw⟩ := Finset.mem_image.mp hw
  have h₀ := stopped_bounds t x
  rw [hw] at h₀
  obtain ⟨_,hkeep,hlarge⟩ := he x hx
  have hh := surviving_height ht hlarge hkeep
  rw [hw] at hh
  let s := E.filter (fun z => stopped t z = w)
  have hsub : s ⊆ fiber a X w.length w := by
    intro z hz
    obtain ⟨hz,hzw⟩ := Finset.mem_filter.mp hz
    refine mem_fiber.mpr ⟨(he z hz).1,?_⟩
    rw [← hzw,stopped_trace]
  have hcard : 2^w.length * s.card ≤ 3*X := by
    have hle := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) h₀.2.2.1
    have hmul := Nat.mul_le_mul_left (2^w.length) (Finset.card_le_card hsub)
    have hm := hmul.trans (fiber_bounds a X w.length (w:=w) rfl).1
    omega
  have hreal : (2:ℝ)^w.length * (s.card:ℝ) ≤ 3*(X:ℝ) := by exact_mod_cast hcard
  have hw₀ := mass_pos w
  change (s.card:ℝ) ≤ _
  calc
    _ = ((2:ℝ)^w.length * (s.card:ℝ)) *
        (R^cost w * Real.exp (-bTilt * height w) * mass w) := by
      conv_lhs => rw [← one_mul (s.card:ℝ), ← change_of_weight w]
      ring
    _ ≤ (3*(X:ℝ)) * (R^t * Real.exp (2*bTilt) * mass w) :=
      mul_le_mul hreal (affine_price h₀.1 hh) (by positivity) (by positivity)
    _ = _ := by unfold price; ring

lemma filter_partition {α : Type} (s : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (s.filter P).card + (s.filter (fun x => ¬ P x)).card = s.card := by
  exact Finset.filter_card_add_filter_neg_card_eq_card P

lemma charge_small (s : Finset ℕ) (t : ℕ) :
    (s.card:ℝ) ≤ t + ((s.filter fun x => t ≤ x).card:ℝ) := by
  have hsub : s.filter (fun x => ¬ t ≤ x) ⊆ Finset.range t := by
    intro x hx
    exact Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hx).2)
  have hsmall := Finset.card_le_card hsub
  rw [Finset.card_range] at hsmall
  have ht := filter_partition s (fun x => t ≤ x)
  have h : s.card ≤ t + (s.filter fun x => t ≤ x).card := by omega
  exact_mod_cast h

def avoidTerm (t k : ℕ) : ℝ := (1-hitWeight k) ^ blocks t k

lemma avoidTerm_nonneg (t k : ℕ) : 0 ≤ avoidTerm t k :=
  pow_nonneg (sub_nonneg.mpr (hitWeight_lt_one k).le) _

lemma numerator (a X t k : ℕ) (ht : 0 < t) (htX : t = horizon X) (hk : 0 < k) :
    ((misses a X t k).card:ℝ) ≤ t + price * (X:ℝ) * R^t * avoidTerm t k := by
  let E := (misses a X t k).filter (fun x => t ≤ x)
  have he : ∀ x ∈ E, x ∈ interval a X ∧ NoDrop t x ∧ t ≤ x := by
    intro x hx
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hx
    obtain ⟨hs,_⟩ := Finset.mem_filter.mp hm
    obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hs
    exact ⟨hi,hn,hl⟩
  have hb : ∀ x ∈ E, ¬ Hit k t x := by
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  have hp := price_pos
  have hr := R_pos
  exact (charge_small (misses a X t k) t).trans (add_le_add le_rfl
    ((transfer_large E ht htX he).trans
      (mul_le_mul_of_nonneg_left (stopped_avoid_bound hk E hb) (by positivity))))

/-! ## Division of the two estimates: equation (4) of the shared manuscript. -/

def errorShape (t k : ℕ) : ℝ :=
  (t:ℝ) * Real.sqrt (t:ℝ) * (avoidTerm t k + (t:ℝ) / (2*R)^t)

lemma small_normalization {X t : ℕ} (ht : 0 < t) (htX : t = horizon X) :
    (t:ℝ) ≤ 2 * (X:ℝ) * R^t * ((t:ℝ)/(2*R)^t) := by
  have hr := R_pos
  have hu : (2:ℝ)^t ≤ 2 * (X:ℝ) := by
    exact_mod_cast (horizon_bounds ht htX).2.1
  calc
    _ = (2:ℝ)^t * R^t * ((t:ℝ)/(2*R)^t) := by
      rw [← mul_pow]
      field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by positivity))
      (by positivity)

lemma count_split (a X t k : ℕ) :
    ((hits a X t k).card:ℝ) + ((misses a X t k).card:ℝ) =
      ((survivors a X t).card:ℝ) := by
  unfold hits misses
  exact_mod_cast filter_partition (survivors a X t) (Hit k t)

lemma gap_identity {a X k : ℕ}
    (hd : 0 < ((survivors a X (horizon X)).card:ℝ)) :
    |proportion a X k - 1| =
       ((misses a X (horizon X) k).card:ℝ) / ((survivors a X (horizon X)).card:ℝ) := by
  have he : proportion a X k - 1 =
      -(((misses a X (horizon X) k).card:ℝ) / ((survivors a X (horizon X)).card:ℝ)) := by
    unfold proportion
    rw [div_sub_one hd.ne', ← neg_div]
    congr 1
    linarith [count_split a X (horizon X) k]
  rw [he,abs_neg,abs_of_nonneg (by positivity)]

/-- All constants are independent of the interval location and of k.
    The conclusion includes eventual nonemptiness of the conditioning set. -/
theorem paper_eq_four :
    ∃ M : ℝ, 0 < M ∧ ∀ a X k : ℕ, 10 ≤ horizon X → 0 < k →
      0 < (survivors a X (horizon X)).card ∧
      |proportion a X k - 1| ≤ M * errorShape (horizon X) k := by
  obtain ⟨A,hA,hd⟩ := denominator
  have hp := price_pos
  have hR := R_pos
  let B := price + 2
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B / A, div_pos hB hA, ?_⟩
  intro a X k ht hk
  let t := horizon X
  let D : ℝ := (survivors a X t).card
  let N : ℝ := (misses a X t k).card
  let Z := (t:ℝ)/(2*R)^t
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hT : 0 < t := by change 10 ≤ t at ht; omega
  have hX := (horizon_bounds hT (show t = horizon X from rfl)).2.2
  have hden : A * X * R^t ≤ D * t * Real.sqrt (t:ℝ) := hd a X t ht rfl
  have hD : 0 < D := by
    by_contra! h
    have hneg := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg t)) (Real.sqrt_nonneg (t:ℝ))
    exact not_lt_of_ge (hden.trans hneg) (by positivity)
  have hmiss : N ≤ t + price * (X:ℝ) * R^t * avoidTerm t k :=
    numerator a X t k hT rfl hk
  have hsm : (t:ℝ) ≤ 2 * (X:ℝ) * R^t * Z := small_normalization (X := X) hT rfl
  have hg := avoidTerm_nonneg t k
  have hboth : N ≤ (B * (X:ℝ) * R^t) * (avoidTerm t k + Z) := by
    have h1 : (2:ℝ) ≤ B := by dsimp [B]; linarith
    have h2 : price ≤ B := by dsimp [B]; linarith
    have hs' : (t:ℝ) ≤ B * (X:ℝ) * R^t * Z := hsm.trans (by gcongr)
    have hb' : price * (X:ℝ) * R^t * avoidTerm t k ≤
        B * (X:ℝ) * R^t * avoidTerm t k := by gcongr
    rw [mul_add]
    exact hmiss.trans ((add_le_add hs' hb').trans_eq (add_comm _ _))
  constructor
  · change 0 < (survivors a X t).card
    exact_mod_cast (show 0 < ((survivors a X t).card:ℝ) from hD)
  · rw [gap_identity (a := a) (X := X) (k := k) hD]
    change N / D ≤ B/A * ((t:ℝ)*Real.sqrt (t:ℝ)*(avoidTerm t k + Z))
    apply (div_le_iff₀ hD).mpr
    calc
      N ≤ _ := hboth
      _ = B/A * (A*(X:ℝ)*R^t) * (avoidTerm t k + Z) := by field_simp <;> ring
      _ ≤ B/A * (D*t*Real.sqrt (t:ℝ)) * (avoidTerm t k + Z) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hden (by positivity))
          (add_nonneg hg hZ)
      _ = _ := by ring

/-! ## The final comparison in §1, with a uniform threshold.

Write y = log t and d = log (1/q).  In the permitted range we have
t q^(k-1) ≥ exp(ε y).  The cubic term suffices to dominate y².
We prove a concrete bound by t⁻⁴ on each summand inside the parentheses. -/

def scale : ℝ := Real.log (1/q)

lemma scale_pos : 0 < scale :=
  Real.log_pos ((one_lt_div q_pos).mpr q_lt_one)

lemma scale_eq : scale = -Real.log q := by
  rw [scale, Real.log_div one_ne_zero q_pos.ne', Real.log_one, zero_sub]

def InRange (ε : ℝ) (t k : ℕ) : Prop :=
  0 < k ∧ (k:ℝ) ≤ (1-ε) * Real.logb (1/q) (t:ℝ)

lemma inRange_iff {ε : ℝ} {t k : ℕ} :
    InRange ε t k ↔ 0 < k ∧ (k:ℝ)*scale ≤ (1-ε)*Real.log (t:ℝ) := by
  unfold InRange Real.logb
  rw [← mul_div_assoc, le_div_iff₀ scale_pos]

lemma exp_monomial (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    x^m ≤ Real.exp ((m:ℝ)*x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx (by linarith [Real.add_one_le_exp x]) m

lemma range_lower {ε : ℝ} {t k : ℕ} (ht : 0 < (t:ℝ)) (h : InRange ε t k) :
    Real.exp (ε * Real.log (t:ℝ)) ≤ (t:ℝ) * q^(k-1) := by
  obtain ⟨hk,hr⟩ := inRange_iff.mp h
  have hq := q_pos
  have hlogq : Real.log q = -scale := by rw [scale_eq, neg_neg]
  apply (Real.le_log_iff_exp_le (show 0 < (t:ℝ)*q^(k-1) by positivity)).mp
  rw [Real.log_mul ht.ne' (by positivity), Real.log_pow, Nat.cast_sub hk, Nat.cast_one,
    hlogq]
  linarith [scale_pos]

lemma block_lower {ε : ℝ} {t k : ℕ} (hε : 0 < ε)
    (ht : 0 < (t:ℝ)) (h : InRange ε t k)
    (hy : 1 ≤ Real.log (t:ℝ))
    (hbig : 486 / (ε^3 * scale) < Real.log (t:ℝ)) :
    4 * Real.log (t:ℝ) ≤ (blocks t k:ℝ) * hitWeight k := by
  let y := Real.log (t:ℝ)
  let z := q^(k-1)
  let m : ℝ := blocks t k
  have hd := scale_pos
  have hq := q_pos
  have hz : 0 < z := pow_pos hq _
  have hz1 : z ≤ 1 := pow_le_one₀ hq.le q_lt_one.le
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  obtain ⟨hk,hr⟩ := inRange_iff.mp h
  have hky : (k:ℝ) * scale ≤ y :=
    hr.trans (mul_le_of_le_one_left hy0.le (by linarith))
  have htm : (t:ℝ) < 2 * ((k:ℝ) * (m+1)) := by
    have hn : t < 2 * (k * (blocks t k + 1)) := by
      have hdiv : t/2 < k * (blocks t k + 1) := Nat.lt_mul_div_succ (t/2) hk
      omega
    dsimp only [m]
    exact_mod_cast hn
  by_contra! hb
  change m * (p*z) < 4*y at hb
  have hsmall : (m+1) * z ≤ 9 * y := by
    have hp := mul_le_mul_of_nonneg_right p_bounds.1.le (mul_nonneg hm hz.le)
    change 1 ≤ y at hy
    linarith
  have hupper : scale * ((t:ℝ)*z) ≤ 18*y^2 := by
    calc
      _ ≤ scale * (2 * ((k:ℝ) * (m+1)) * z) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htm.le hz.le) hd.le
      _ = 2 * ((k:ℝ)*scale) * ((m+1)*z) := by ring
      _ ≤ 2 * y * (9*y) := mul_le_mul
        (mul_le_mul_of_nonneg_left hky (by norm_num)) hsmall (by positivity) (by positivity)
      _ = _ := by ring
  have hlower : (ε*y/3)^3 ≤ (t:ℝ)*z := by
    calc
      _ ≤ Real.exp ((↑(3:ℕ):ℝ) * (ε*y/3)) := exp_monomial _ (by positivity) _
      _ = Real.exp (ε*y) := by congr 1; push_cast; ring
      _ ≤ _ := range_lower ht h
  have hlarge : 486 < y * (ε^3 * scale) :=
    (div_lt_iff₀ (by positivity)).mp hbig
  have hfinal := mul_lt_mul_of_pos_right hlarge (pow_pos hy0 2)
  linarith [mul_le_mul_of_nonneg_left hlower hd.le]

lemma avoid_power {ε : ℝ} {t k : ℕ} (hε : 0 < ε)
    (ht : 0 < (t:ℝ)) (h : InRange ε t k)
    (hy : 1 ≤ Real.log (t:ℝ))
    (hbig : 486 / (ε^3 * scale) < Real.log (t:ℝ)) :
    (t:ℝ)^4 * avoidTerm t k ≤ 1 := by
  have hb := block_lower hε ht h hy hbig
  have he : 1-hitWeight k ≤ Real.exp (-hitWeight k) := by
    linarith [Real.add_one_le_exp (-hitWeight k)]
  have ha : avoidTerm t k ≤ Real.exp ((blocks t k:ℝ) * (-hitWeight k)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (hitWeight_lt_one k).le) he _
  have hpow : (t:ℝ)^4 = Real.exp (4 * Real.log (t:ℝ)) := by
    have ht' := Real.exp_nat_mul (Real.log (t:ℝ)) 4
    rw [Real.exp_log ht] at ht'
    norm_num at ht'
    exact ht'.symm
  calc
    _ ≤ (t:ℝ)^4 * Real.exp ((blocks t k:ℝ) * (-hitWeight k)) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    _ ≤ 1 := by
      rw [hpow, ← Real.exp_add, Real.exp_le_one_iff]
      linarith

lemma small_power {t : ℕ}
    (ht : 6^6 / (Real.log (2*R))^6 ≤ (t:ℝ)) :
    (t:ℝ)^4 * ((t:ℝ) / (2*R)^t) ≤ 1 := by
  have hbase : 1 < 2*R := by linarith [R_lower]
  have hpos : 0 < 2*R := zero_lt_one.trans hbase
  let d := Real.log (2*R)
  have hd : 0 < d := Real.log_pos hbase
  have hm : (6:ℝ)^6 ≤ (t:ℝ)*d^6 := (div_le_iff₀ (pow_pos hd 6)).mp ht
  rw [← mul_div_assoc, div_le_one (pow_pos hpos t)]
  calc
    _ = (t:ℝ)^5 := by ring
    _ ≤ ((t:ℝ)*d/6)^6 := by
      linarith [mul_le_mul_of_nonneg_left hm (pow_nonneg (Nat.cast_nonneg t : 0 ≤ (t:ℝ)) 5)]
    _ ≤ Real.exp ((↑(6:ℕ):ℝ)*((t:ℝ)*d/6)) := exp_monomial _ (by positivity) _
    _ = Real.exp ((t:ℝ)*d) := by congr 1; push_cast; ring
    _ = _ := by rw [Real.exp_nat_mul, show Real.exp d = 2*R from Real.exp_log hpos]

/-! ## The Hailstone Divisibility Theorem (Theorem 1) -/

lemma eventually_horizon (c : ℝ) :
    ∀ᶠ X : ℕ in atTop, c < (horizon X : ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt c
  refine eventually_atTop.mpr ⟨2^n + 1, ?_⟩
  intro X hX
  have hh : n < horizon X :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < (2:ℕ))).mpr hX
  exact hn.trans (by exact_mod_cast hh)

lemma eventually_log_horizon (c : ℝ) :
    ∀ᶠ X : ℕ in atTop, c < Real.log (horizon X:ℝ) := by
  filter_upwards [eventually_horizon (Real.exp c)] with X hX
  exact (Real.lt_log_iff_exp_lt ((Real.exp_pos c).trans hX)).mpr hX

lemma eventually_ten : ∀ᶠ X : ℕ in atTop, 10 ≤ horizon X := by
  filter_upwards [eventually_horizon 10] with X hX
  exact_mod_cast hX.le

lemma scaled_error {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, InRange ε (horizon X) k →
      (horizon X:ℝ) * errorShape (horizon X) k ≤ 2 := by
  filter_upwards [eventually_horizon 1, eventually_log_horizon 1,
    eventually_log_horizon (486 / (ε^3 * scale)),
    eventually_horizon (6^6 / (Real.log (2*R))^6)] with X h1 h2 h3 h4
  intro k hk
  let t := horizon X
  have ht : 1 ≤ (t:ℝ) := h1.le
  have ht0 : 0 < (t:ℝ) := zero_lt_one.trans_le ht
  have hA := avoid_power hε ht0 hk h2.le h3
  have hB : (t:ℝ)^4 * ((t:ℝ) / (2*R)^t) ≤ 1 := small_power h4.le
  have hS : Real.sqrt (t:ℝ) ≤ (t:ℝ) :=
    (Real.sqrt_le_left ht0.le).mpr (by nlinarith)
  have hpow : (t:ℝ) * ((t:ℝ) * Real.sqrt (t:ℝ)) ≤ (t:ℝ)^4 := by
    calc
      _ ≤ (t:ℝ) * ((t:ℝ) * (t:ℝ)) := by gcongr
      _ = (t:ℝ)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ ht (by decide : 3 ≤ (4:ℕ))
  have hr := R_pos
  have hz : 0 ≤ avoidTerm t k + (t:ℝ)/(2*R)^t :=
    add_nonneg (avoidTerm_nonneg t k) (by positivity)
  change (t:ℝ) * errorShape t k ≤ 2
  rw [errorShape, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hpow hz).trans
  rw [mul_add]
  linarith

/-- The same threshold works for every location a and all k in the
    indicated logarithmic window.  This includes the positivity of the
    conditioning count, so no limit is obtained via division by zero. -/
theorem hailstone_uniform (ε : ℝ) (hε : 0 < ε) (_hε1 : ε < 1) :
    ∀ δ : ℝ, 0 < δ → ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ a k : ℕ, 0 < a → 0 < k →
      (k:ℝ) ≤ (1-ε)*Real.logb (1/q) (horizon X:ℝ) →
        0 < (survivors a X (horizon X)).card ∧ |proportion a X k - 1| < δ := by
  intro δ hδ
  obtain ⟨M,hM,hbound⟩ := paper_eq_four
  apply eventually_atTop.mp
  filter_upwards [eventually_ten, scaled_error hε,
    eventually_horizon (2*M/δ)] with X hX herr hlarge
  intro a k _ha hk hkr
  obtain ⟨hd,he⟩ := hbound a X k hX hk
  refine ⟨hd, he.trans_lt ?_⟩
  have ht : 0 < (horizon X:ℝ) := by exact_mod_cast (show 0 < horizon X by omega)
  have hlim := (div_lt_iff₀ hδ).mp hlarge
  have hu := mul_le_mul_of_nonneg_left (herr k ⟨hk,hkr⟩) hM.le
  refine lt_of_mul_lt_mul_left ?_ ht.le
  linarith

lemma fixed_in_range (k : ℕ) (hk : 0 < k) :
    ∀ᶠ X : ℕ in atTop, InRange (1/2) (horizon X) k := by
  filter_upwards [eventually_log_horizon (2 * (k:ℝ) * scale)] with X hX
  exact inRange_iff.mpr ⟨hk, by linarith⟩

/-- The fixed k version of (1), with the position quantified after X₀. -/
theorem hailstone_fixed_uniform (k : ℕ) (hk : 0 < k) :
    ∀ δ : ℝ, 0 < δ → ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ a : ℕ, 0 < a →
      0 < (survivors a X (horizon X)).card ∧ |proportion a X k - 1| < δ := by
  intro δ hδ
  obtain ⟨N,hN⟩ := hailstone_uniform (1/2) (by norm_num) (by norm_num) δ hδ
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop N, fixed_in_range k hk] with X hX hR
  exact fun a ha => hN X hX a k ha hk hR.2

/-- Equation (1), in limit notation.  Even the left end of the interval
    may be chosen as a function of X. -/
theorem hailstone_divisibility (k : ℕ) (hk : 0 < k)
    (a : ℕ → ℕ) (ha : ∀ X, 0 < a X) :
    Tendsto (fun X => proportion (a X) X k) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨N,hN⟩ := hailstone_fixed_uniform k hk δ hδ
  refine eventually_atTop.mpr ⟨N, fun X hX => ?_⟩
  rw [Real.dist_eq]
  exact (hN X hX (a X) (ha X)).2

/-- Both the location and the exponent may vary. -/
theorem hailstone_moving (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (a k : ℕ → ℕ) (ha : ∀ X, 0 < a X)
    (hk : ∀ᶠ X : ℕ in atTop, InRange ε (horizon X) (k X)) :
    Tendsto (fun X => proportion (a X) X (k X)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨N,hN⟩ := hailstone_uniform ε hε hε1 δ hδ
  filter_upwards [eventually_ge_atTop N, hk] with X hX hR
  rw [Real.dist_eq]
  exact (hN X hX (a X) (k X) (ha X) hR.1 hR.2).2

end Hailstone
end
