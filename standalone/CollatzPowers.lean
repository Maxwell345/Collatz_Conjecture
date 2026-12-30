import Mathlib

/-!
# 考拉兹轨道中的首次下降与二进赋值
# First descent and dyadic valuations in Collatz orbits

这是 2026 年 12 月 30 日手稿的 Lean 4 证明草稿合集，未编译，未经内核验证。
本文件按依赖顺序收录工程中的证明模块，未重复引入本地文件。
只需将本文件放入具备 Mathlib 的环境，不要同时导入拆分版。
主定理从 Hailstone.hailstone_uniform 和 Hailstone.hailstone_divisibility 读起。

有些推导是带条件的。式（25）、（53）、（62）的相关估计及子空间定理特例
均未在本文件中完整证明。手稿第 8 至 14 号结果及第 19、20、22 号结果
未给出完整证明，具体范围请见工程包中的 MAP.md。
本稿不表示考拉兹猜想已经解决。

Uncompiled source for review. Target versions are Lean and mathlib v4.24.0.
All included local modules appear below in dependency order. Module names
refer to the companion project. Neither file layout has been typechecked.
Some arguments take explicit, unproved inputs. Check the full theorem types.
-/

/-! # 01 · Hailstone.lean -/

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

/-! # 02 · Frequency.lean -/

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

/-! # 03 · Orbits.lean -/

/-!
# Logical scope and exact finite cylinders, §§1–3
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

lemma C_pos {x : ℕ} (hx : 0 < x) : 0 < C x := by
  unfold C
  split <;> omega

lemma iterate_pos {x : ℕ} (hx : 0 < x) (n : ℕ) : 0 < C^[n] x := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact C_pos ih

def ReachesOne (x : ℕ) : Prop := ∃ j : ℕ, C^[j] x = 1

/-- The observation about a hypothetical least counterexample at the start of §1. -/
theorem least_counterexample {x : ℕ} (hx : 0 < x) (hn : ¬ ReachesOne x)
    (hmin : ∀ y, 0 < y → y < x → ReachesOne y) (t : ℕ) : NoDrop t x := by
  intro j _
  by_contra! h
  obtain ⟨i,hi⟩ := hmin _ (iterate_pos hx j) h
  exact hn ⟨i+j,by rw [Function.iterate_add_apply,hi]⟩

lemma hit_pullback {k t x d : ℕ} (h : Hit k t (C^[d] x)) : Hit k (t+d) x := by
  obtain ⟨i,hi,hd⟩ := h
  exact ⟨i+d,by omega,by rw [Function.iterate_add_apply]; exact hd⟩

/-- A finite form of the x+1 argument. An odd orbit avoiding multiples
    of 4 for 2n ordinary operations stays in the one-halving branch. -/
lemma avoid_four_affine {x n : ℕ} (hx : bit x = true) (hn : ¬ Hit 2 (2*n) x) :
    2^n * (T^[n] x + 1) = 3^n * (x+1) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h₁ := (when_one hx).2.1
    have h₂ := (when_one hx).2.2
    have hnot : ¬ (2^2 ∣ C x) := fun h => hn ⟨1,by omega,h⟩
    have hy : bit (T x) = true := by
      have hm : T x % 2 ≠ 0 := by
        intro hm
        apply hnot
        change 4 ∣ C x
        omega
      simp [bit,hm]
    have he : C^[2] x = T x := by
      have h := clocks x
      rw [hx] at h
      exact h
    have hs : ¬ Hit 2 (2*n) (T x) := by
      intro h
      rw [← he] at h
      apply hn
      rw [Nat.mul_succ]
      exact hit_pullback h
    have hadd : 2 * (T x + 1) = 3 * (x+1) := by omega
    rw [Function.iterate_succ_apply, pow_succ, pow_succ]
    calc
      _ = 2 * (2^n * (T^[n] (T x)+1)) := by ring
      _ = 2 * (3^n * (T x+1)) := by rw [ih hy hs]
      _ = 3^n * (2 * (T x + 1)) := by ring
      _ = _ := by rw [hadd]; ring

lemma avoid_four_dvd {x n : ℕ} (hx : bit x = true) (hn : ¬ Hit 2 (2*n) x) :
    2^n ∣ x+1 := by
  have hc : Nat.Coprime (2^n) (3^n) := (show Nat.Coprime 2 3 by decide).pow _ _
  apply hc.dvd_of_dvd_mul_left
  rw [← avoid_four_affine hx hn]
  exact dvd_mul_right _ _

lemma odd_hits_four {x : ℕ} (hx : bit x = true) : Hit 2 (2*(x+1)) x := by
  by_contra h
  have hl := Nat.le_of_dvd (Nat.succ_pos x) (avoid_four_dvd hx h)
  exact (Nat.not_lt_of_ge hl) Nat.lt_two_pow_self

/-- The elementary statement in the scope paragraph following Theorem 3. -/
theorem hits_four (x : ℕ) (_hx : 0 < x) : ∃ j : ℕ, 4 ∣ C^[j] x := by
  by_cases h : 4 ∣ x
  · exact ⟨0,h⟩
  cases hb : bit x with
  | true =>
    obtain ⟨j,_,hj⟩ := odd_hits_four hb
    exact ⟨j,hj⟩
  | false =>
    have he : 2 * C x = x := by rw [(when_zero hb).2.2,(when_zero hb).2.1]
    have hy : bit (C x) = true := by
      have hm : C x % 2 ≠ 0 := by omega
      simp [bit,hm]
    obtain ⟨j,_,hj⟩ := odd_hits_four hy
    exact ⟨j+1,by rw [Function.iterate_succ_apply]; exact hj⟩

lemma cycle_one (j : ℕ) : C^[j] 1 = 1 ∨ C^[j] 1 = 4 ∨ C^[j] 1 = 2 := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h|h|h <;> rw [h] <;> decide

theorem cycle_avoids_eight (j : ℕ) : ¬ (8 ∣ C^[j] 1) := by
  rcases cycle_one j with h|h|h <;> rw [h] <;> decide

/-- The convention in §§2–3 is H_k ≥ t, as opposed to H_k > t in (4). -/
def Waiting (k t x : ℕ) : Prop := ∀ j : ℕ, j < t → ¬ (2^k ∣ C^[j] x)
def waitingSet (a X t k : ℕ) : Finset ℕ := (interval a X).filter (Waiting k t)
def B (a X t k : ℕ) : ℕ := (waitingSet a X t k).card

lemma waiting_succ_iff (k t x : ℕ) : Waiting k (t+1) x ↔ ¬ Hit k t x := by
  constructor
  · rintro h ⟨j,hj,hd⟩
    exact h j (by omega) hd
  · intro h j hj hd
    exact h ⟨j,by omega,hd⟩

lemma waiting_mono {k k' t x : ℕ} (h : k ≤ k') (hw : Waiting k t x) :
    Waiting k' t x := by
  intro j hj hd
  exact hw j hj (dvd_trans (Nat.pow_dvd_pow 2 h) hd)

lemma waiting_subset (a X t : ℕ) {k k' : ℕ} (h : k ≤ k') :
    waitingSet a X t k ⊆ waitingSet a X t k' := by
  intro x hx
  obtain ⟨hx,hw⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx,waiting_mono h hw⟩

lemma waiting_and_surviving (a X t k : ℕ) :
    waitingSet a X (t+1) k ∩ survivors a X t = misses a X t k := by
  ext x
  simp only [waitingSet, survivors, misses, Finset.mem_inter, Finset.mem_filter,
    waiting_succ_iff]
  tauto

/-! ## Equation (14), with the invertible factor 3^K left on the left -/

def leadingZeros (h : ℕ) := List.replicate h false
def cylinderCode (h : ℕ) (w : Word) := (leadingZeros h ++ w) ++ [true]

@[simp] lemma leading_length (h : ℕ) : (leadingZeros h).length = h := by simp [leadingZeros]
@[simp] lemma leading_ones (h : ℕ) : ones (leadingZeros h) = 0 := by
  simp [leadingZeros,ones,List.count_replicate]

@[simp] lemma cylinder_length (h : ℕ) (w : Word) :
    (cylinderCode h w).length = h + w.length + 1 := by simp [cylinderCode]

lemma leading_offset (h : ℕ) (w : Word) :
    offset (leadingZeros h ++ w) = 2^h * offset w := by
  induction h with
  | zero => simp [leadingZeros]
  | succ h ih =>
    rw [show leadingZeros (h+1) = false::leadingZeros h from List.replicate_succ,
      List.cons_append, offset, ih, pow_succ']
    simp [mul_assoc]

lemma odd_modEq_one {x : ℕ} (hb : bit x = true) : x ≡ 1 [MOD 2] := by
  have h := (when_one hb).1
  change x % 2 = 1 % 2
  omega

lemma right_end {x : ℕ} {u : Word}
    (hu : bits (u.length+1) x = u ++ [true]) :
    bits u.length x = u ∧ bit (T^[u.length] x) = true := by
  have e : bits (u++[true]).length x = u++[true] := by
    simpa only [List.length_append,List.length_singleton] using hu
  obtain ⟨hp,he⟩ := bits_split e
  exact ⟨hp, by simpa [bits] using he⟩

lemma residue_forward {x h : ℕ} {w : Word}
    (hw : bits (h+w.length+1) x = cylinderCode h w) :
    3^ones w * x + 2^h * offset w ≡ 2^(h+w.length) [MOD 2^(h+w.length+1)] := by
  let u := leadingZeros h ++ w
  have hl : u.length = h+w.length := by simp [u]
  have he : bits (u.length+1) x = u++[true] := by rw [hl]; exact hw
  obtain ⟨hp,hb⟩ := right_end he
  have hm := (odd_modEq_one hb).mul_left' (2^u.length)
  rw [affine, hp, mul_one, ← pow_succ, hl] at hm
  have ho : ones u = ones w := by simp [u]
  have hf : offset u = 2^h * offset w := leading_offset _ _
  rw [ho,hf] at hm
  exact hm

/-- Equivalent to the paper's congruence after multiplying by 3^K.
    The last true bit imposes the odd endpoint and gives the extra +1. -/
theorem paper_eq_fourteen (x h : ℕ) (w : Word) :
    bits (h+w.length+1) x = cylinderCode h w ↔
      3^ones w * x + 2^h * offset w ≡ 2^(h+w.length) [MOD 2^(h+w.length+1)] := by
  refine ⟨residue_forward, ?_⟩
  intro hx
  let n := h+w.length+1
  have hw : cylinderCode h w ∈ (interval 0 (2^n)).image (bits n) := by
    rw [period_image]
    exact mem_words.mpr (cylinder_length h w)
  obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hw
  have hy' := residue_forward (x:=y) (h:=h) (w:=w) hy
  have hc : Nat.Coprime (2^n) (3^ones w) := (show Nat.Coprime 2 3 by decide).pow _ _
  have hxy : x ≡ y [MOD 2^n] :=
    Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_right_cancel' _ (hx.trans hy'.symm))
  exact (bits_of_modEq hxy).trans hy

lemma fiber_discrepancy (a X n : ℕ) {w : Word} (hw : w.length=n) :
    |((fiber a X n w).card:ℝ) - (X:ℝ)/(2:ℝ)^n| ≤ 1 := by
  let d : ℕ := 2^n
  have hd : 0 < d := by unfold d; positivity
  have hu := (fiber_bounds a X n hw).1
  have hc : X/d ≤ (fiber a X n w).card := by
    have h := Finset.card_le_card (fiber_mono a n w (Nat.mul_div_le X d))
    change (fiber a (2^n*(X/d)) n w).card ≤ _ at h
    rw [fiber_multiple _ _ _ hw] at h
    exact h
  have hl : X ≤ 2^n*(fiber a X n w).card + 2^n := by
    have hp := Nat.lt_mul_div_succ X hd
    have hh := Nat.mul_le_mul_left d hc
    rw [Nat.mul_succ] at hp
    change X ≤ d*(fiber a X n w).card + d
    omega
  have h₁ : (2:ℝ)^n*(fiber a X n w).card ≤ (X:ℝ)+2^n := by exact_mod_cast hu
  have h₂ : (X:ℝ) ≤ (2:ℝ)^n*(fiber a X n w).card+2^n := by exact_mod_cast hl
  have hpos : 0 < (2:ℝ)^n := by positivity
  apply abs_le.mpr
  constructor
  · have h : (X:ℝ)/(2:ℝ)^n ≤ (fiber a X n w).card + (1:ℝ) :=
      (div_le_iff₀ hpos).mpr (by linarith)
    linarith
  · have h : ((fiber a X n w).card:ℝ)-1 ≤ (X:ℝ)/(2:ℝ)^n :=
      (le_div_iff₀ hpos).mpr (by linarith)
    linarith

theorem cylinder_discrepancy (a X h : ℕ) (w : Word) :
    |((fiber a X (h+w.length+1) (cylinderCode h w)).card:ℝ) -
      (X:ℝ) / (2:ℝ)^(h+w.length+1)| ≤ 1 :=
  fiber_discrepancy a X _ (cylinder_length h w)

end Hailstone
end

/-! # 04 · Renewal.lean -/

/-!
# The waiting model, §§2–3 and Appendix A
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.

The finite-cap distribution tileProb m is different from the p,q used
in Hailstone.lean. Its parameter solves the ordinary-duration equation.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

def fair (a : ℕ) : ℝ := (1/2:ℝ)^a
def atRoot (w : ℝ) (a : ℕ) : ℝ := fair a / w^(a+1)
def total (m : ℕ) (w : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, atRoot w (i+1)
def firstMoment (m : ℕ) (w : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, ((i:ℝ)+1) * atRoot w (i+1)

lemma fair_pos (a : ℕ) : 0 < fair a := by unfold fair; positivity

lemma fair_succ (a : ℕ) : fair (a+1) = fair a / 2 := by
  rw [fair, fair, pow_succ]
  ring

lemma fair_sum (m : ℕ) :
    (∑ i ∈ Finset.range m, fair (i+1)) = 1 - fair m := by
  induction m with
  | zero => simp [fair]
  | succ m ih => rw [Finset.sum_range_succ,ih,fair_succ]; ring

lemma atRoot_pos {w : ℝ} (hw : 0 < w) (a : ℕ) : 0 < atRoot w a :=
  div_pos (fair_pos _) (pow_pos hw _)

lemma atRoot_decreases {x y : ℝ} (hx : 0 < x) (h : x < y) (a : ℕ) :
    atRoot y a < atRoot x a :=
  div_lt_div_of_pos_left (fair_pos _) (pow_pos hx _)
    (pow_lt_pow_left₀ h hx.le (Nat.succ_ne_zero a))

lemma total_decreases {m : ℕ} {x y : ℝ} (hm : 0 < m) (hx : 0 < x) (h : x < y) :
    total m y < total m x := by
  refine Finset.sum_lt_sum_of_nonempty ⟨0,Finset.mem_range.mpr hm⟩ ?_
  exact fun i _ => atRoot_decreases hx h (i+1)

lemma moment_decreases {m : ℕ} {x y : ℝ} (hm : 0 < m) (hx : 0 < x) (h : x < y) :
    firstMoment m y < firstMoment m x := by
  refine Finset.sum_lt_sum_of_nonempty ⟨0,Finset.mem_range.mpr hm⟩ ?_
  exact fun i _ => mul_lt_mul_of_pos_left (atRoot_decreases hx h (i+1)) (by positivity)

lemma total_continuous (m : ℕ) {x : ℝ} (hx : 0 < x) : ContinuousAt (total m) x := by
  induction m with
  | zero =>
    have e : total 0 = fun _ => 0 := by funext u; simp [total]
    rw [e]
    exact continuousAt_const
  | succ m ih =>
    have e : total (m+1) = fun u => total m u + atRoot u (m+1) := by
      funext u
      unfold total
      rw [Finset.sum_range_succ]
    rw [e]
    have hc : ContinuousAt (fun u => atRoot u (m+1)) x := by
      unfold atRoot
      exact continuousAt_const.div (continuousAt_id.pow _) (pow_pos hx _).ne'
    exact ih.add hc

lemma total_at_one (m : ℕ) : total m 1 = 1 - fair m := by
  simp only [total, atRoot, one_pow, div_one, fair_sum]

lemma total_at_half (m : ℕ) : total m (1/2) = (m:ℝ)*2 := by
  have h (a : ℕ) : atRoot (1/2) a = 2 := by
    rw [atRoot, fair, pow_succ]
    field_simp
    <;> ring
  simp [total,h]

theorem waiting_root_exists {m : ℕ} (hm : 0 < m) :
    ∃! w : ℝ, 0 < w ∧ total m w = 1 := by
  have hcont : ContinuousOn (total m) (Set.Icc (1/2) 1) := by
    intro x hx
    exact (total_continuous m (by linarith [hx.1])).continuousWithinAt
  have hu : total m 1 < 1 := by rw [total_at_one]; linarith [fair_pos m]
  have hl : 1 < total m (1/2) := by
    rw [total_at_half]
    have h : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    linarith
  obtain ⟨w,hw,hwe⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ)/2 ≤ 1)
    hcont (show (1:ℝ) ∈ Set.Icc (total m 1) (total m (1/2)) from ⟨hu.le,hl.le⟩)
  have hw0 : 0 < w := by linarith [hw.1]
  refine ⟨w,⟨hw0,hwe⟩,?_⟩
  rintro v ⟨hv,he⟩
  rcases lt_trichotomy v w with h|h|h
  · linarith [total_decreases hm hv h]
  · exact h
  · linarith [total_decreases hm hw0 h]

def omegaM (m : ℕ) : ℝ :=
  if h : 0 < m then Classical.choose (waiting_root_exists h).exists else 1
def tileProb (m a : ℕ) : ℝ := atRoot (omegaM m) a
def meanGap (m : ℕ) : ℝ := firstMoment m (omegaM m)
def drift (m : ℕ) : ℝ := (theta - meanGap m)/(1+meanGap m)
def timeScale (m : ℕ) : ℝ := 1 + 1 / meanGap m
def rM (m : ℕ) : ℝ := 1/(2*omegaM m)
def Z (m : ℕ) (z : ℝ) : ℝ := ∑ i ∈ Finset.range m, z^(i+1)

lemma root_spec {m : ℕ} (hm : 0 < m) :
    0 < omegaM m ∧ total m (omegaM m) = 1 := by
  rw [omegaM,dif_pos hm]
  exact Classical.choose_spec (waiting_root_exists hm).exists

lemma root_pos (m : ℕ) : 0 < omegaM m := by
  by_cases h : 0 < m
  · exact (root_spec h).1
  · simp [omegaM,h]

lemma prob_pos (m a : ℕ) : 0 < tileProb m a := atRoot_pos (root_pos m) _

theorem paper_eq_eight {m : ℕ} (hm : 0 < m) :
    (∑ i ∈ Finset.range m, tileProb m (i+1)) = 1 := (root_spec hm).2

lemma below_root {m : ℕ} {w : ℝ} (hm : 0 < m) (_hw : 0 < w) (h : 1 < total m w) :
    w < omegaM m := by
  by_contra! hn
  rcases hn.eq_or_lt with he|he
  · rw [← he,(root_spec hm).2] at h; exact (lt_irrefl _ h)
  · linarith [total_decreases hm (root_pos m) he,(root_spec hm).2]

lemma above_root {m : ℕ} {w : ℝ} (hm : 0 < m) (hw : 0 < w) (h : total m w < 1) :
    omegaM m < w := by
  by_contra! hn
  rcases hn.eq_or_lt with he|he
  · rw [he,(root_spec hm).2] at h; exact (lt_irrefl _ h)
  · linarith [total_decreases hm hw he,(root_spec hm).2]

lemma root_lt_one {m : ℕ} (hm : 0 < m) : omegaM m < 1 :=
  above_root hm one_pos (by rw [total_at_one]; linarith [fair_pos m])

lemma root_step {m : ℕ} (hm : 0 < m) : omegaM m < omegaM (m+1) := by
  refine below_root (Nat.succ_pos _) (root_pos m) ?_
  have h : total (m+1) (omegaM m) =
      total m (omegaM m) + atRoot (omegaM m) (m+1) := Finset.sum_range_succ _ _
  rw [h,(root_spec hm).2]
  exact lt_add_of_pos_right _ (atRoot_pos (root_pos m) _)

lemma root_mono {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : omegaM m ≤ omegaM n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih => exact ih.trans (root_step (hm.trans_le h)).le

lemma tile_prob_formula (m a : ℕ) :
    tileProb m a = (rM m)^a / omegaM m := by
  rw [tileProb,atRoot,fair,rM, pow_succ, div_mul_eq_div_div,
    show (1:ℝ)/(2*omegaM m) = (1/2)/omegaM m by rw [div_div], div_pow (1/2:ℝ) (omegaM m) a]

lemma Z_root {m : ℕ} (hm : 0 < m) : Z m (rM m) = omegaM m := by
  have h := paper_eq_eight hm
  simp only [tile_prob_formula, ← Finset.sum_div] at h
  exact (div_eq_one_iff_eq (root_pos m).ne').mp h

/-! ## Equation (9) and the sign of the reference drift -/

lemma mean_eq (m : ℕ) :
    meanGap m = ∑ i ∈ Finset.range m, ((i:ℝ)+1)*tileProb m (i+1) := rfl

lemma gap_from_top (c : ℝ) {m : ℕ} (hm : 0 < m) :
    c + 1 - meanGap m = ∑ i ∈ Finset.range m, (c-i)*tileProb m (i+1) := by
  calc
    _ = (c+1) * (∑ i ∈ Finset.range m, tileProb m (i+1)) - meanGap m := by
      rw [paper_eq_eight hm,mul_one]
    _ = _ := by
      rw [mean_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring

lemma mean_step {m : ℕ} (hm : 0 < m) : meanGap m < meanGap (m+1) := by
  have h₀ := gap_from_top (m:ℝ) hm
  have h₁ := gap_from_top (m:ℝ) (Nat.succ_pos m)
  rw [Finset.sum_range_succ, sub_self, zero_mul, add_zero] at h₁
  have h : (∑ i ∈ Finset.range m, ((m:ℝ)-i)*tileProb (m+1) (i+1)) <
      ∑ i ∈ Finset.range m, ((m:ℝ)-i)*tileProb m (i+1) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0,Finset.mem_range.mpr hm⟩ ?_
    intro i hi
    have hv : (i:ℝ) < m := by exact_mod_cast Finset.mem_range.mp hi
    exact mul_lt_mul_of_pos_left (atRoot_decreases (root_pos m) (root_step hm) _)
      (sub_pos.mpr hv)
  linarith

lemma mean_mono {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : meanGap m ≤ meanGap n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih => exact ih.trans (mean_step (hm.trans_le h)).le

lemma omega_two : 0.88464 < omegaM 2 ∧ omegaM 2 < 0.88465 := by
  constructor
  · apply below_root (by decide) (by norm_num)
    norm_num [total, Finset.sum_range_succ, atRoot, fair]
  · apply above_root (by decide) (by norm_num)
    norm_num [total, Finset.sum_range_succ, atRoot, fair]

lemma omega_three : 0.94966 < omegaM 3 ∧ omegaM 3 < 0.94967 := by
  constructor
  · apply below_root (by decide) (by norm_num)
    norm_num [total, Finset.sum_range_succ, atRoot, fair]
  · apply above_root (by decide) (by norm_num)
    norm_num [total, Finset.sum_range_succ, atRoot, fair]

lemma omega_four : 0.976 < omegaM 4 := by
  apply below_root (by decide) (by norm_num)
  norm_num [total, Finset.sum_range_succ, atRoot, fair]

lemma mean_two : 1.361 < meanGap 2 ∧ meanGap 2 < 1.362 := by
  unfold meanGap
  constructor
  · refine lt_trans ?_ (moment_decreases (by decide) (root_pos 2) omega_two.2)
    norm_num [firstMoment, Finset.sum_range_succ, atRoot, fair]
  · refine lt_trans (moment_decreases (by decide) (by norm_num) omega_two.1) ?_
    norm_num [firstMoment, Finset.sum_range_succ, atRoot, fair]

lemma mean_three : 1.599 < meanGap 3 ∧ meanGap 3 < 1.600 := by
  unfold meanGap
  constructor
  · refine lt_trans ?_ (moment_decreases (by decide) (root_pos 3) omega_three.2)
    norm_num [firstMoment, Finset.sum_range_succ, atRoot, fair]
  · refine lt_trans (moment_decreases (by decide) (by norm_num) omega_three.1) ?_
    norm_num [firstMoment, Finset.sum_range_succ, atRoot, fair]

/-- Reduced integer exponents in the two power comparisons of Appendix A. -/
lemma theta_fine : 1.584 < theta ∧ theta < 1.585 := by
  have hl : Real.log ((2:ℝ)^198) < Real.log ((3:ℝ)^125) :=
    Real.log_lt_log (by positivity) (by norm_num)
  have hu : Real.log ((3:ℝ)^200) < Real.log ((2:ℝ)^317) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow,Real.log_pow] at hl hu
  push_cast at hl hu
  unfold theta
  constructor
  · exact (lt_div_iff₀ log2_pos).mpr (by linarith)
  · exact (div_lt_iff₀ log2_pos).mpr (by linarith)

theorem paper_eq_nine :
    1.361 < meanGap 2 ∧ meanGap 2 < 1.362 ∧ 1.362 < theta ∧ theta < 1.599 ∧
    1.599 < meanGap 3 ∧ meanGap 3 < 1.600 :=
  ⟨mean_two.1, mean_two.2, by linarith [theta_fine.1], by linarith [theta_fine.2],
    mean_three.1, mean_three.2⟩

theorem drift_switch : 0 < drift 2 ∧ ∀ m : ℕ, 3 ≤ m → drift m < 0 := by
  constructor
  · unfold drift
    exact div_pos (by linarith [mean_two.2,theta_fine.1]) (by linarith [mean_two.1])
  · intro m hm
    have h := mean_mono (by decide : 0 < (3:ℕ)) hm
    exact div_neg_of_neg_of_pos (by linarith [mean_three.1,theta_fine.2])
      (by linarith [mean_three.1])

lemma fair_le_prob {m : ℕ} (hm : 0 < m) (a : ℕ) : fair a ≤ tileProb m a := by
  rw [tileProb,atRoot]
  exact (le_div_iff₀ (pow_pos (root_pos m) _)).mpr
    (mul_le_of_le_one_right (fair_pos a).le
      (pow_le_one₀ (root_pos m).le (root_lt_one hm).le))

lemma fair_moment (m : ℕ) :
    (∑ i ∈ Finset.range m, ((i:ℝ)+1)*fair (i+1)) = 2 - ((m:ℝ)+2)*fair m := by
  induction m with
  | zero => norm_num [fair]
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,fair_succ,Nat.cast_succ]
    ring

lemma mean_bounds {m : ℕ} (hm : 0 < m) :
    2 - ((m:ℝ)+2)*fair m ≤ meanGap m ∧ meanGap m ≤ 2 - fair m := by
  constructor
  · rw [← fair_moment, mean_eq]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (fair_le_prob hm _) (by positivity)
  · have hs : (m:ℝ)+1-meanGap m ≥
        ∑ i ∈ Finset.range m, ((m:ℝ)-i)*fair (i+1) := by
      rw [gap_from_top _ hm]
      refine Finset.sum_le_sum ?_
      intro i hi
      have h : (i:ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hi).le
      exact mul_le_mul_of_nonneg_left (fair_le_prob hm _) (sub_nonneg.mpr h)
    have he : (∑ i ∈ Finset.range m, ((m:ℝ)-i)*fair (i+1)) =
        ((m:ℝ)+1)*(1-fair m) - (2-((m:ℝ)+2)*fair m) := by
      rw [← fair_moment, ← fair_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith

theorem mean_tends_two : Tendsto meanGap atTop (𝓝 2) := by
  have h₀ : Tendsto fair atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h₁ : Tendsto (fun m : ℕ => (m:ℝ)*fair m) atTop (𝓝 0) := by
    simpa only [pow_one, fair] using
      tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h₂ : Tendsto (fun m : ℕ => 2-((m:ℝ)+2)*fair m) atTop (𝓝 2) := by
    simpa only [add_mul,mul_zero,add_zero,sub_zero] using
      (tendsto_const_nhds (x:=(2:ℝ)) (f:=atTop)).sub (h₁.add (h₀.const_mul 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂
    (tendsto_const_nhds (x:=(2:ℝ))) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact (mean_bounds hm).1
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact (mean_bounds hm).2.trans (sub_le_self _ (fair_pos m).le)

/-! ## Equations (10), (13), (15). Finite tilted stopping paths

Use a natural remaining duration. All nonpositive remainders of the
paper are represented by zero. No infinite product construction is needed.
-/

abbrev Tiles := List ℕ

def paths (m r : ℕ) : Finset Tiles :=
  if h : r = 0 then {[]} else
    (Finset.range m).biUnion fun i =>
      (paths m (r-(i+2))).image (List.cons (i+1))
termination_by r
decreasing_by omega

def duration (v : Tiles) := v.sum + v.length
def tileWord (v : Tiles) : Word := v.flatMap needle
def pathMass (m : ℕ) (v : Tiles) : ℝ := (v.map (tileProb m)).prod
def renewal (m r : ℕ) : ℝ := ∑ v ∈ paths m r, fair v.sum
def waitingMass (m t : ℕ) : ℝ :=
  ∑ h ∈ Finset.range (m+1), fair (h+1) * renewal m (t-(h+1))

@[simp] lemma paths_zero (m : ℕ) : paths m 0 = {[]} := by rw [paths, dif_pos rfl]
@[simp] lemma duration_nil : duration [] = 0 := rfl

lemma duration_cons (a : ℕ) (v : Tiles) : duration (a::v) = a+1+duration v := by
  simp only [duration, List.sum_cons, List.length_cons]
  omega

@[simp] lemma pathMass_nil (m : ℕ) : pathMass m [] = 1 := rfl

lemma pathMass_cons (m a : ℕ) (v : Tiles) :
    pathMass m (a::v) = tileProb m a * pathMass m v := by simp [pathMass]

lemma pathMass_pos (m : ℕ) (v : Tiles) : 0 < pathMass m v := by
  induction v with
  | nil => simp
  | cons a v ih => rw [pathMass_cons]; exact mul_pos (prob_pos _ _) ih

lemma paths_pos (m : ℕ) {r : ℕ} (hr : 0 < r) :
    paths m r = (Finset.range m).biUnion fun i =>
      (paths m (r-(i+2))).image (List.cons (i+1)) := by
  rw [paths, dif_neg hr.ne']

lemma path_decomp {m r : ℕ} {v : Tiles} (hr : 0 < r) :
    v ∈ paths m r ↔ ∃ i < m, ∃ u ∈ paths m (r-(i+2)), (i+1)::u = v := by
  rw [paths_pos m hr]
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]

lemma path_cases {m r : ℕ} {v : Tiles} (hv : v ∈ paths m r) :
    (r = 0 ∧ v = []) ∨ ∃ a u, 0 < r ∧ 1 ≤ a ∧ a ≤ m ∧
      u ∈ paths m (r-(a+1)) ∧ v = a::u := by
  by_cases hr : r = 0
  · exact Or.inl ⟨hr,by simpa [hr] using hv⟩
  obtain ⟨i,hi,u,hu,he⟩ := (path_decomp (Nat.pos_of_ne_zero hr)).mp hv
  exact Or.inr ⟨i+1,u,by omega,by omega,by omega,hu,he.symm⟩

lemma path_cons_iff {m r a : ℕ} {v : Tiles} :
    a::v ∈ paths m r ↔ 0 < r ∧ 1 ≤ a ∧ a ≤ m ∧ v ∈ paths m (r-(a+1)) := by
  constructor
  · intro hv
    rcases path_cases hv with ⟨_,h⟩|⟨b,u,hr,hb,hm,hu,he⟩
    · cases h
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    exact ⟨hr,hb,hm,hu⟩
  · rintro ⟨hr,ha,hm,hv⟩
    cases a with
    | zero => omega
    | succ a => exact (path_decomp hr).mpr ⟨a,by omega,v,hv,rfl⟩

lemma path_nil_iff (m r : ℕ) : [] ∈ paths m r ↔ r = 0 := by
  constructor
  · intro h
    rcases path_cases h with ⟨hr,_⟩ | ⟨_,_,_,_,_,_,he⟩
    · exact hr
    · cases he
  · intro h; simp [h]

lemma sum_paths (m : ℕ) {r : ℕ} (hr : 0 < r) (f : Tiles → ℝ) :
    (∑ v ∈ paths m r, f v) =
      ∑ i ∈ Finset.range m, ∑ u ∈ paths m (r-(i+2)), f ((i+1)::u) := by
  rw [paths_pos m hr]
  have hd : Set.PairwiseDisjoint (↑(Finset.range m) : Set ℕ)
      (fun i => (paths m (r-(i+2))).image (List.cons (i+1))) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨s,_,hs⟩ := Finset.mem_image.mp hi
    obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hj
    exact hij (Nat.succ.inj (List.cons.inj (hs.trans ht.symm)).1)
  rw [Finset.sum_biUnion hd]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hinj : Function.Injective (List.cons (i+1) : Tiles → Tiles) :=
    fun _ _ e => (List.cons.inj e).2
  rw [Finset.sum_image hinj.injOn]

lemma path_stats {m r : ℕ} {v : Tiles} (hv : v ∈ paths m r) :
    (tileWord v).length = v.sum ∧ ones (tileWord v) = v.length ∧
    r ≤ duration v ∧ duration v ≤ r+m ∧ v.sum ≤ m*v.length := by
  induction v generalizing r with
  | nil =>
    have hr := (path_nil_iff m r).mp hv
    simp [tileWord,hr]
  | cons a v ih =>
    obtain ⟨hr,ha,hm,hu⟩ := path_cons_iff.mp hv
    obtain ⟨hl,ho,h₁,h₂,h₃⟩ := ih hu
    have e : tileWord (a::v) = needle a ++ tileWord v := rfl
    have hneed : ones (needle a) = 1 := by simp [needle,ones,List.count_cons,List.count_replicate]
    rw [e, List.length_append, needle_len ha, hl, ones_append, hneed, ho,
      List.length_cons, List.sum_cons, duration_cons, Nat.mul_succ]
    omega

/-- The last tile was necessary.  We phrase this for an explicit final
    tile so a zero remaining time cannot masquerade as a positive stop. -/
lemma path_last {m r a : ℕ} {u : Tiles} (hv : u++[a] ∈ paths m r) :
    duration u < r := by
  induction u generalizing r with
  | nil =>
    rw [List.nil_append] at hv
    exact (path_cons_iff.mp hv).1
  | cons b u ih =>
    rw [List.cons_append] at hv
    have h := ih (path_cons_iff.mp hv).2.2.2
    rw [duration_cons]
    omega

theorem paper_eq_thirteen {m r a : ℕ} {u : Tiles} (hv : u++[a] ∈ paths m r) :
    let v := u++[a]
    (tileWord v).length = v.sum ∧ ones (tileWord v) = v.length ∧
      r ≤ duration v ∧ duration v ≤ r+m ∧ duration v - 1 - a < r := by
  obtain ⟨hl,ho,h₁,h₂,_⟩ := path_stats hv
  refine ⟨hl,ho,h₁,h₂,?_⟩
  have h := path_last hv
  change duration (u++[a]) - 1 - a < r
  simp only [duration,List.length_append,List.length_singleton,List.sum_append,
    List.sum_cons,List.sum_nil] at h ⊢
  omega

@[simp] lemma renewal_zero (m : ℕ) : renewal m 0 = 1 := by simp [renewal,fair]

theorem paper_eq_ten (m : ℕ) {r : ℕ} (hr : 0 < r) :
    renewal m r = ∑ i ∈ Finset.range m, fair (i+1)*renewal m (r-(i+2)) := by
  unfold renewal
  rw [sum_paths m hr]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by simp only [List.sum_cons,fair,pow_add]

lemma path_normalization {m : ℕ} (hm : 0 < m) (r : ℕ) :
    (∑ v ∈ paths m r, pathMass m v) = 1 := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr : r = 0
    · simp [hr]
    rw [sum_paths m (Nat.pos_of_ne_zero hr), ← paper_eq_eight hm]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [pathMass_cons, ← Finset.mul_sum, ih (r-(i+2)) (by omega), mul_one]

lemma path_tilt (m : ℕ) (v : Tiles) :
    fair v.sum = omegaM m ^ duration v * pathMass m v := by
  induction v with
  | nil => simp [fair]
  | cons a v ih =>
    have h : fair a = omegaM m^(a+1) * tileProb m a := by
      rw [tileProb, atRoot, mul_div_cancel₀ _ (pow_pos (root_pos m) _).ne']
    have hf : fair (a::v).sum = fair a * fair v.sum := by
      simp only [List.sum_cons,fair,pow_add]
    rw [hf,h,ih,duration_cons,pow_add,pathMass_cons]
    ring

theorem paper_eq_fifteen (m r : ℕ) :
    renewal m r = omegaM m^r *
      ∑ v ∈ paths m r, pathMass m v * omegaM m^(duration v-r) := by
  rw [renewal, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro v hv
  have h := (path_stats hv).2.2.1
  rw [path_tilt m, mul_left_comm (omegaM m^r), ← pow_add, Nat.add_sub_of_le h, mul_comm]

/-! ## Uniform constants in the waiting model -/

lemma fair_le_one (a : ℕ) : fair a ≤ 1 :=
  pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

lemma root_squared {m : ℕ} (hm : 0 < m) : 1 - fair m ≤ omegaM m ^ 2 := by
  have hpos := root_pos m
  have hle := (root_lt_one hm).le
  calc
    _ = ∑ i ∈ Finset.range m, fair (i+1) := (fair_sum m).symm
    _ ≤ ∑ i ∈ Finset.range m, omegaM m ^ 2 * tileProb m (i+1) := by
      refine Finset.sum_le_sum ?_
      intro i _
      have h : fair (i+1) = omegaM m^(i+1+1)*tileProb m (i+1) := by
        rw [tileProb, atRoot, mul_div_cancel₀ _ (pow_pos hpos _).ne']
      rw [h]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hpos.le hle (by omega))
        (prob_pos _ _).le
    _ = _ := by rw [← Finset.mul_sum, paper_eq_eight hm,mul_one]

lemma root_lower {m : ℕ} (hm : 0 < m) : 1 - fair m ≤ omegaM m :=
  (root_squared hm).trans (by
    rw [sq]; exact mul_le_of_le_one_right (root_pos _).le (root_lt_one hm).le)

lemma root_converges : Tendsto omegaM atTop (𝓝 1) := by
  have h₀ : Tendsto fair atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hl : Tendsto (fun m => 1-fair m) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub h₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl
    (tendsto_const_nhds (x:=(1:ℝ))) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm; exact root_lower hm
  · filter_upwards [eventually_ge_atTop 1] with m hm; exact (root_lt_one hm).le

lemma linear_fair (m : ℕ) : (m:ℝ)*fair m ≤ 1/2 := by
  cases m with
  | zero => norm_num
  | succ j =>
    have h : ((j+1:ℕ):ℝ) ≤ 2^j := by
      exact_mod_cast (show j+1 ≤ 2^j from Nat.lt_two_pow_self)
    have he : fair j = 1/(2:ℝ)^j := by rw [fair,div_pow,one_pow]
    rw [fair_succ, he, ← mul_div_assoc, mul_one_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr h) (by norm_num)

lemma root_power {m : ℕ} (hm : 0 < m) : 1/2 ≤ omegaM m ^ m := by
  have hl := fair_le_one m
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -fair m by linarith) m
  rw [← sub_eq_add_neg] at h
  calc
    _ ≤ 1 + (m:ℝ)*(-fair m) := by linarith [linear_fair m]
    _ ≤ (1 - fair m)^m := h
    _ ≤ _ := pow_le_pow_left₀ (by linarith) (root_lower hm) _

lemma overshoot_bounds {m r : ℕ} (hm : 0 < m) {v : Tiles} (hv : v ∈ paths m r) :
    1/2 ≤ omegaM m^(duration v-r) ∧ omegaM m^(duration v-r) ≤ 1 := by
  have h := (path_stats hv).2.2.2.1
  have hp := (root_pos m).le
  have hw := (root_lt_one hm).le
  exact ⟨(root_power hm).trans (pow_le_pow_of_le_one hp hw (by omega)), pow_le_one₀ hp hw⟩

lemma renewal_bounds {m : ℕ} (hm : 0 < m) (r : ℕ) :
    omegaM m^r * (1/2) ≤ renewal m r ∧ renewal m r ≤ omegaM m^r := by
  have hs := path_normalization hm r
  have hp := (pow_pos (root_pos m) r).le
  rw [paper_eq_fifteen]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hp
    calc
      _ = ∑ v ∈ paths m r, pathMass m v * (1/2) := by rw [← Finset.sum_mul,hs,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun v hv =>
        mul_le_mul_of_nonneg_left (overshoot_bounds hm hv).1 (pathMass_pos m v).le
  · calc
      _ ≤ omegaM m^r * (∑ v ∈ paths m r, pathMass m v) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv =>
          mul_le_of_le_one_right (pathMass_pos m v).le (overshoot_bounds hm hv).2) hp
      _ = _ := by rw [hs,mul_one]

lemma renewal_pos {m : ℕ} (hm : 0 < m) (r : ℕ) : 0 < renewal m r :=
  lt_of_lt_of_le (mul_pos (pow_pos (root_pos m) r) (by norm_num)) (renewal_bounds hm r).1

lemma rM_bounds {m : ℕ} (hm : 2 ≤ m) : 0 < rM m ∧ rM m < 0.566 := by
  have hl := root_mono (by decide : 0 < (2:ℕ)) hm
  have hp := root_pos m
  unfold rM
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith [omega_two.1])⟩

lemma waiting_summand {m : ℕ} (hm : 0 < m) (t h : ℕ) :
    fair (h+1) * renewal m (t-(h+1)) ≤ omegaM m^t * rM m^(h+1) := by
  have hp := root_pos m
  have hr : 0 < rM m := by unfold rM; positivity
  have hpow : fair (h+1) = omegaM m^(h+1) * rM m^(h+1) := by
    rw [← mul_pow, rM, mul_one_div, show omegaM m/(2*omegaM m) = 1/2 by field_simp] <;> rfl
  calc
    _ ≤ fair (h+1) * omegaM m^(t-(h+1)) :=
      mul_le_mul_of_nonneg_left (renewal_bounds hm _).2 (fair_pos _).le
    _ = omegaM m^(h+1+(t-(h+1))) * rM m^(h+1) := by rw [hpow,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hp.le (root_lt_one hm).le (by omega)) (pow_pos hr _).le

/-- The first assertion in (16), with absolute constants 1/4 and 2. -/
theorem waiting_scale {m : ℕ} (hm : 2 ≤ m) (t : ℕ) :
    omegaM m^t / 4 ≤ waitingMass m t ∧ waitingMass m t ≤ 2 * omegaM m^t := by
  have hm' : 0 < m := by omega
  have hp := root_pos m
  have hu := (root_lt_one hm').le
  constructor
  · have h : ∀ h ∈ Finset.range (m+1), 0 ≤ fair (h+1)*renewal m (t-(h+1)) :=
      fun _ _ => (mul_pos (fair_pos _) (renewal_pos hm' _)).le
    have hb := Finset.single_le_sum h (Finset.mem_range.mpr (Nat.succ_pos m))
    have hpow : omegaM m^t ≤ omegaM m^(t-1) := pow_le_pow_of_le_one hp.le hu (Nat.sub_le _ _)
    refine le_trans ?_ hb
    norm_num [fair]
    <;> linarith [(renewal_bounds hm' (t-1)).1]
  · have hz : Z (m+1) (rM m) ≤ 2 := by
      have he : Z (m+1) (rM m) = Z m (rM m) + rM m^(m+1) := Finset.sum_range_succ _ _
      rw [he,Z_root hm']
      have hr := rM_bounds hm
      linarith [pow_le_one₀ hr.1.le (show rM m ≤ 1 by linarith [hr.2]) (n:=m+1)]
    calc
      _ ≤ ∑ h ∈ Finset.range (m+1), omegaM m^t * rM m^(h+1) :=
        Finset.sum_le_sum fun h _ => waiting_summand hm' t h
      _ = omegaM m^t * Z (m+1) (rM m) := by rw [← Finset.mul_sum] <;> rfl
      _ ≤ _ := by rw [mul_comm (2:ℝ)]; exact mul_le_mul_of_nonneg_left hz (pow_pos hp _).le

end Hailstone
end

/-! # 05 · Waiting.lean -/

/-!
# Stopped tiles and actual ordinary time, §3
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.

Every admissible packet gives one cylinder and the packets partition
the waiting set. A duration r counts the ordinary steps still needed
after the initial odd input, hence the subtraction of h+1.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

def Reads (w : Word) (x : ℕ) : Prop := bits w.length x = w
def Run (h x : ℕ) : Prop := Reads (leadingZeros h ++ [true]) x

lemma reads_cons (b : Bool) (u : Word) (x : ℕ) :
    Reads (b::u) x ↔ bit x = b ∧ Reads u (T x) := by
  simp only [Reads,List.length_cons,bits,List.cons.injEq]

@[simp] lemma run_zero (x : ℕ) : Run 0 x ↔ bit x = true := by
  simp [Run,leadingZeros,Reads,bits]

lemma run_succ (h x : ℕ) : Run (h+1) x ↔ bit x = false ∧ Run h (C x) := by
  rw [Run,show leadingZeros (h+1) = false :: leadingZeros h from List.replicate_succ,
    List.cons_append,reads_cons]
  constructor
  · rintro ⟨hb,hu⟩
    exact ⟨hb,by rw [(when_zero hb).2.2]; exact hu⟩
  · rintro ⟨hb,hu⟩
    rw [(when_zero hb).2.2] at hu
    exact ⟨hb,hu⟩

lemma run_unique {h g x : ℕ} (hh : Run h x) (hg : Run g x) : h = g := by
  induction h generalizing g x with
  | zero =>
    have hb := (run_zero x).mp hh
    cases g with
    | zero => rfl
    | succ g => have he := ((run_succ _ _).mp hg).1; simp [hb] at he
  | succ h ih =>
    obtain ⟨hb,hr⟩ := (run_succ _ _).mp hh
    cases g with
    | zero => simp [hb] at hg
    | succ g => exact congrArg Nat.succ (ih hr ((run_succ _ _).mp hg).2)

lemma run_odd {h x : ℕ} (hr : Run h x) : bit (C^[h] x) = true := by
  induction h generalizing x with
  | zero => exact (run_zero x).mp hr
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    exact ih ((run_succ _ _).mp hr).2

lemma run_factor {h x : ℕ} (hr : Run h x) : x = 2^h * C^[h] x := by
  induction h generalizing x with
  | zero => simp
  | succ h ih =>
    obtain ⟨hb,hr⟩ := (run_succ _ _).mp hr
    have he : 2*C x = x := by rw [(when_zero hb).2.2, (when_zero hb).2.1]
    rw [Function.iterate_succ_apply,pow_succ',mul_assoc,← ih hr,he]

lemma run_valuation {h x : ℕ} (hr : Run h x) : 2^h ∣ x ∧ ¬ 2^(h+1) ∣ x := by
  refine ⟨⟨C^[h] x,run_factor hr⟩,?_⟩
  intro hd
  have hodd := (when_one (run_odd hr)).1
  rw [run_factor hr,pow_succ] at hd
  exact hodd (Nat.mod_eq_zero_of_dvd
    ((Nat.mul_dvd_mul_iff_left (show 0 < (2:ℕ)^h by positivity)).mp hd))

lemma run_bounded {m x : ℕ} (hn : ¬ (2^(m+1) ∣ x)) : ∃ h ≤ m, Run h x := by
  induction m generalizing x with
  | zero =>
    have he : x % 2 ≠ 0 := fun h => hn (by simpa using Nat.dvd_of_mod_eq_zero h)
    exact ⟨0,le_rfl,(run_zero x).mpr (by simp [bit,he])⟩
  | succ m ih =>
    cases hb : bit x with
    | true => exact ⟨0,Nat.zero_le _,(run_zero x).mpr hb⟩
    | false =>
      have hd : ¬ 2^(m+1) ∣ C x := by
        intro hd
        have e := mul_dvd_mul_left 2 hd
        rw [(when_zero hb).2.2, (when_zero hb).2.1, ← pow_succ'] at e
        exact hn e
      obtain ⟨h,hl,hr⟩ := ih hd
      exact ⟨h+1,by omega,(run_succ _ _).mpr ⟨hb,hr⟩⟩

lemma run_safe {h m x : ℕ} (hr : Run h x) (hm : h ≤ m) : ¬ 2^(m+1) ∣ x :=
  fun hd => (run_valuation hr).2 (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hd)

lemma reads_leading (h x : ℕ) (u : Word) :
    Reads (leadingZeros h ++ (true::u)) x ↔ Run h x ∧ Reads (true::u) (C^[h] x) := by
  induction h generalizing x with
  | zero =>
    change Reads (true::u) x ↔ Run 0 x ∧ Reads (true::u) x
    rw [run_zero,reads_cons]
    tauto
  | succ h ih =>
    rw [show leadingZeros (h+1) = false :: leadingZeros h from List.replicate_succ,
      List.cons_append, reads_cons, ih, run_succ, Function.iterate_succ_apply]
    cases hb : bit x with
    | false => rw [(when_zero hb).2.2]; tauto
    | true => simp

lemma waiting_step (k t x : ℕ) :
    Waiting k (t+1) x ↔ ¬ 2^k ∣ x ∧ Waiting k t (C x) := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),?_⟩
    intro j hj
    have h' := h (j+1) (by omega)
    rw [Function.iterate_succ_apply] at h'
    exact h'
  · rintro ⟨hx,h⟩ j hj
    cases j with
    | zero => exact hx
    | succ j => rw [Function.iterate_succ_apply]; exact h j (by omega)

@[simp] lemma waiting_zero (k x : ℕ) : Waiting k 0 x := by
  intro j hj
  omega

lemma waiting_run {h m x : ℕ} (hr : Run h x) (hm : h ≤ m) (t : ℕ) :
    Waiting (m+1) t x ↔ Waiting (m+1) (t-h) (C^[h] x) := by
  induction h generalizing x t with
  | zero => simp
  | succ h ih =>
    cases t with
    | zero => simp
    | succ t =>
      have h' := ((run_succ _ _).mp hr).2
      rw [waiting_step, and_iff_right (run_safe hr hm), Function.iterate_succ_apply,
        Nat.succ_sub_succ_eq_sub]
      exact ih h' (by omega) t

lemma waiting_odd {m x : ℕ} (hx : bit x = true) (t : ℕ) :
    Waiting (m+1) (t+1) x ↔ Waiting (m+1) t (C x) := by
  rw [waiting_step, and_iff_right (run_safe ((run_zero x).mpr hx) (Nat.zero_le m))]

lemma waiting_round {m x : ℕ} (hx : bit x = true) (t : ℕ) :
    Waiting (m+1) t x ↔ Waiting (m+1) (t-1+1) x := by
  cases t with
  | zero => simp [waiting_odd hx]
  | succ t => simp

/-! ## Unique coding by a leading run followed by complete tiles -/

def ReadsTiles (v : Tiles) (x : ℕ) : Prop := Reads (tileWord v ++ [true]) x

@[simp] lemma readsTiles_nil (x : ℕ) : ReadsTiles [] x ↔ bit x = true := by
  simp [ReadsTiles,tileWord,Reads,bits]

lemma tile_head (v : Tiles) : ∃ u : Word, tileWord v ++ [true] = true::u := by
  cases v with
  | nil => exact ⟨[],rfl⟩
  | cons a v => exact ⟨(leadingZeros (a-1) ++ tileWord v) ++ [true],rfl⟩

lemma reads_cylinder (h x : ℕ) (v : Tiles) :
    Reads (cylinderCode h (tileWord v)) x ↔ Run h x ∧ ReadsTiles v (C^[h] x) := by
  obtain ⟨u,hu⟩ := tile_head v
  unfold cylinderCode ReadsTiles
  rw [List.append_assoc,hu,reads_leading]

lemma odd_C_even {x : ℕ} (hx : bit x = true) : bit (C x) = false := by
  have h := (when_one hx).1
  rw [(when_one hx).2.2]
  have he : (3*x+1)%2 = 0 := by omega
  simp [bit,he]

lemma readsTiles_cons {a : ℕ} (ha : 0 < a) (v : Tiles) (x : ℕ) :
    ReadsTiles (a::v) x ↔ bit x = true ∧ Run a (C x) ∧
      ReadsTiles v (C^[a] (C x)) := by
  cases a with
  | zero => omega
  | succ i =>
    have he : tileWord ((i+1)::v) ++ [true] =
        true :: cylinderCode i (tileWord v) := by
      simp [tileWord,needle,cylinderCode,leadingZeros]
    rw [ReadsTiles,he,reads_cons,reads_cylinder,run_succ,Function.iterate_succ_apply]
    cases hb : bit x with
    | false => simp
    | true =>
      have hc : C (C x) = T x := by
        have ht := clocks x
        rw [hb] at ht
        exact ht
      rw [odd_C_even hb,hc]
      tauto

lemma odd_packet_iff (m r x : ℕ) (hx : bit x = true) :
    Waiting (m+1) (r+1) x ↔ ∃ v ∈ paths m r, ReadsTiles v x := by
  induction r using Nat.strong_induction_on generalizing x with
  | h r ih =>
    by_cases hr : r = 0
    · simp [hr,waiting_odd hx,hx]
    have hpos : 0 < r := Nat.pos_of_ne_zero hr
    rw [waiting_odd hx]
    constructor
    · intro hw
      obtain ⟨a,ha,hu⟩ := run_bounded (m:=m) (x:=C x) (hw 0 hpos)
      have ha' : 0 < a := by
        by_contra! hz
        have hh := (run_zero (C x)).mp (show Run 0 (C x) by
          rw [show 0 = a by omega]; exact hu)
        rw [odd_C_even hx] at hh
        contradiction
      have he := run_odd hu
      have hnext := (waiting_round he (r-a)).mp ((waiting_run hu ha r).mp hw)
      rw [show r-a-1 = r-(a+1) by omega] at hnext
      obtain ⟨v,hv,he'⟩ := (ih (r-(a+1)) (by omega) _ he).mp hnext
      exact ⟨a::v,path_cons_iff.mpr ⟨hpos,ha',ha,hv⟩,
        (readsTiles_cons ha' v x).mpr ⟨hx,hu,he'⟩⟩
    · rintro ⟨v,hv,hread⟩
      rcases path_cases hv with ⟨he,_⟩|⟨a,v,_,ha,hm,hv,rfl⟩
      · contradiction
      obtain ⟨_,hu,hv'⟩ := (readsTiles_cons ha v x).mp hread
      have he := run_odd hu
      apply (waiting_run hu hm r).mpr
      apply (waiting_round he (r-a)).mpr
      rw [show r-a-1 = r-(a+1) by omega]
      exact (ih (r-(a+1)) (by omega) _ he).mpr ⟨v,hv,hv'⟩

lemma odd_packet_unique {m r x : ℕ} {u v : Tiles}
    (hu : u ∈ paths m r) (hv : v ∈ paths m r)
    (h₁ : ReadsTiles u x) (h₂ : ReadsTiles v x) : u = v := by
  induction u generalizing v r x with
  | nil =>
    have hr := (path_nil_iff _ _).mp hu
    subst r
    have : v = [] := by simpa using hv
    exact this.symm
  | cons a u ih =>
    obtain ⟨hr,ha,_,hu⟩ := path_cons_iff.mp hu
    cases v with
    | nil => have := (path_nil_iff _ _).mp hv; omega
    | cons b v =>
      obtain ⟨_,hb,_,hv⟩ := path_cons_iff.mp hv
      obtain ⟨_,hu',h₁'⟩ := (readsTiles_cons ha u x).mp h₁
      obtain ⟨_,hv',h₂'⟩ := (readsTiles_cons hb v x).mp h₂
      have he := run_unique hu' hv'
      subst b
      exact congrArg (List.cons a) (ih hu hv h₁' h₂')

abbrev Packet := ℕ × Tiles

def packets (m t : ℕ) : Finset Packet :=
  (Finset.range (m+1)).biUnion fun h =>
    (paths m (t-(h+1))).image fun v => (h,v)

def packetWord (z : Packet) := cylinderCode z.1 (tileWord z.2)

lemma mem_packets {m t h : ℕ} {v : Tiles} :
    (h,v) ∈ packets m t ↔ h ≤ m ∧ v ∈ paths m (t-(h+1)) := by
  constructor
  · intro hz
    obtain ⟨j,hj,hv⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hv
    change (j,u) = (h,v) at he
    cases he
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hj),hu⟩
  · rintro ⟨hh,hv⟩
    exact Finset.mem_biUnion.mpr ⟨h,Finset.mem_range.mpr (Nat.lt_succ_of_le hh),
      Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩

lemma packet_unique {m t x : ℕ} {z z' : Packet}
    (hz : z ∈ packets m t) (hz' : z' ∈ packets m t)
    (he : Reads (packetWord z) x) (he' : Reads (packetWord z') x) : z = z' := by
  rcases z with ⟨h,v⟩
  rcases z' with ⟨g,u⟩
  obtain ⟨hh,hv⟩ := (reads_cylinder h x v).mp he
  obtain ⟨hg,hu⟩ := (reads_cylinder g x u).mp he'
  have hhg := run_unique hh hg
  subst g
  have e := odd_packet_unique (mem_packets.mp hz).2 (mem_packets.mp hz').2 hv hu
  rw [e]

theorem waiting_code (m t x : ℕ) (ht : 0 < t) :
    Waiting (m+1) t x ↔ ∃ z ∈ packets m t, Reads (packetWord z) x := by
  constructor
  · intro hw
    obtain ⟨h,hm,hr⟩ := run_bounded (m:=m) (x:=x) (hw 0 ht)
    have he := run_odd hr
    have hs := (waiting_round he (t-h)).mp ((waiting_run hr hm t).mp hw)
    rw [show t-h-1 = t-(h+1) by omega] at hs
    obtain ⟨v,hv,hread⟩ := (odd_packet_iff _ _ _ he).mp hs
    exact ⟨(h,v),mem_packets.mpr ⟨hm,hv⟩,(reads_cylinder h x v).mpr ⟨hr,hread⟩⟩
  · rintro ⟨⟨h,v⟩,hz,he⟩
    obtain ⟨hm,hv⟩ := mem_packets.mp hz
    obtain ⟨hr,hread⟩ := (reads_cylinder h x v).mp he
    apply (waiting_run hr hm t).mpr
    apply (waiting_round (run_odd hr) (t-h)).mpr
    rw [show t-h-1 = t-(h+1) by omega]
    exact (odd_packet_iff _ _ _ (run_odd hr)).mpr ⟨v,hv,hread⟩

/-! ## Exact finite disintegration and its rounding error -/

def packetStarts (a X : ℕ) (z : Packet) : Finset ℕ :=
  fiber a X (packetWord z).length (packetWord z)

def selected (a X : ℕ) (E : Finset Packet) : Finset ℕ := E.biUnion (packetStarts a X)
def packetMass (z : Packet) := fair (packetWord z).length
def refMass (E : Finset Packet) : ℝ := ∑ z ∈ E, packetMass z

lemma mem_packetStarts {a X x : ℕ} {z : Packet} :
    x ∈ packetStarts a X z ↔ x ∈ interval a X ∧ Reads (packetWord z) x :=
  mem_fiber

theorem packets_partition (a X m t : ℕ) (ht : 0 < t) :
    waitingSet a X t (m+1) = selected a X (packets m t) := by
  ext x
  rw [waitingSet, Finset.mem_filter, waiting_code _ _ _ ht, selected, Finset.mem_biUnion]
  constructor
  · rintro ⟨hx,z,hz,hr⟩
    exact ⟨z,hz,mem_packetStarts.mpr ⟨hx,hr⟩⟩
  · rintro ⟨z,hz,hr⟩
    obtain ⟨hx,he⟩ := mem_packetStarts.mp hr
    exact ⟨hx,z,hz,he⟩

lemma selected_card (a X : ℕ) {m t : ℕ} {E : Finset Packet} (hE : E ⊆ packets m t) :
    (selected a X E).card = ∑ z ∈ E, (packetStarts a X z).card := by
  apply Finset.card_biUnion
  intro z hz u hu hne
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  exact hne (packet_unique (hE hz) (hE hu) (mem_packetStarts.mp hx).2
    (mem_packetStarts.mp hx').2)

lemma sum_packets (m t : ℕ) (f : Packet → ℝ) :
    (∑ z ∈ packets m t, f z) =
      ∑ h ∈ Finset.range (m+1), ∑ v ∈ paths m (t-(h+1)), f (h,v) := by
  have hd : Set.PairwiseDisjoint (↑(Finset.range (m+1)) : Set ℕ)
      (fun h => (paths m (t-(h+1))).image (fun v => (h,v))) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hi hj
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hi
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hj
    exact hij (congrArg Prod.fst (hu.trans hv.symm))
  rw [packets,Finset.sum_biUnion hd]
  refine Finset.sum_congr rfl ?_
  intro h _
  have hinj : Function.Injective (fun v : Tiles => (h,v)) :=
    fun _ _ he => congrArg Prod.snd he
  rw [Finset.sum_image hinj.injOn]

lemma packet_length {h m t : ℕ} {v : Tiles} (hz : (h,v) ∈ packets m t) :
    (packetWord (h,v)).length = h+v.sum+1 := by
  change (cylinderCode h (tileWord v)).length = _
  rw [cylinder_length,(path_stats (mem_packets.mp hz).2).1]

lemma packet_mass {h m t : ℕ} {v : Tiles} (hz : (h,v) ∈ packets m t) :
    packetMass (h,v) = fair (h+1)*fair v.sum := by
  rw [packetMass,packet_length hz,show h+v.sum+1 = h+1+v.sum by omega]
  simp only [fair,pow_add]

/-- Summing the fair-bit masses gives exactly b_m(t), including the
    endpoint condition, even when the path of complete tiles is empty. -/
theorem packet_reference (m t : ℕ) : refMass (packets m t) = waitingMass m t := by
  rw [refMass, sum_packets, waitingMass]
  refine Finset.sum_congr rfl ?_
  intro h hh
  rw [renewal,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro v hv
  exact packet_mass (m:=m) (t:=t)
    (mem_packets.mpr ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hh),hv⟩)

lemma packet_rounding (a X : ℕ) (z : Packet) :
    |((packetStarts a X z).card:ℝ) - X*packetMass z| ≤ 1 := by
  rw [packetMass, fair, div_pow, one_pow, mul_one_div]
  exact fiber_discrepancy a X _ (w:=packetWord z) rfl

theorem event_rounding (a X : ℕ) {m t : ℕ} {E : Finset Packet} (hE : E ⊆ packets m t) :
    |((selected a X E).card:ℝ) - X*refMass E| ≤ (E.card:ℝ) := by
  rw [selected_card a X hE, Nat.cast_sum, refMass, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ z ∈ E, |((packetStarts a X z).card:ℝ) - X*packetMass z| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ E, (1:ℝ) := Finset.sum_le_sum fun z _ => packet_rounding a X z
    _ = _ := by simp

theorem B_rounding (a X m t : ℕ) (ht : 0 < t) :
    |(B a X t (m+1):ℝ) - X*waitingMass m t| ≤ ((packets m t).card:ℝ) := by
  rw [B,packets_partition _ _ _ _ ht,← packet_reference]
  exact event_rounding a X (Finset.Subset.refl _)

lemma packet_cylinder_size {h m t : ℕ} {v : Tiles} (hz : (h,v) ∈ packets m t)
    (ht : m < t) :
    (packetWord (h,v)).length + v.length ≤ t+m ∧
    t-1 ≤ h + duration v ∧ h + duration v ≤ t-1+m := by
  obtain ⟨hh,hv⟩ := mem_packets.mp hz
  obtain ⟨_,_,hl,hu,_⟩ := path_stats hv
  rw [packet_length hz]
  unfold duration at *
  omega

/-- Explicit class-by-class estimate, valid for all events, without
    appealing to any asymptotic transfer theorem. -/
lemma packet_small_relative (a X : ℕ) {z : Packet} {δ : ℝ}
    (hδ : (2:ℝ)^(packetWord z).length ≤ δ*X) :
    |((packetStarts a X z).card:ℝ) - X*packetMass z| ≤ δ*X*packetMass z := by
  refine (packet_rounding a X z).trans ?_
  rw [packetMass,fair, div_pow,one_pow, mul_one_div]
  exact (one_le_div (by positivity)).mpr hδ

end Hailstone
end

/-! # 06 · ShortInterval.lean -/

/-!
# §4, translated intervals at the first logarithmic time
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.

The short-path count uses the same 1/4 generating weight as in the
binomial estimate. Summing over the stopped paths first avoids a separate
sum over the possible total lengths.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

def two (x : ℝ) : ℝ := Real.exp (x * Real.log 2)

lemma two_rpow (x : ℝ) : two x = (2:ℝ)^x := by
  rw [two,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),mul_comm]

lemma two_pos (x : ℝ) : 0 < two x := Real.exp_pos _
@[simp] lemma two_zero : two 0 = 1 := by simp [two]
@[simp] lemma two_one : two 1 = 2 := by rw [two,one_mul,Real.exp_log (by norm_num)]

lemma two_add (x y : ℝ) : two (x+y) = two x * two y := by
  rw [two,two,two,add_mul,Real.exp_add]

lemma two_sub (x y : ℝ) : two (x-y) = two x / two y := by
  rw [two,two,two,sub_mul,Real.exp_sub]

lemma two_neg (x : ℝ) : two (-x) = (two x)⁻¹ := by
  rw [two,two,neg_mul,Real.exp_neg]

lemma two_nat (n : ℕ) : two (n:ℝ) = 2^n := by rw [two_rpow,Real.rpow_natCast]

lemma two_mul_nat (n : ℕ) (u : ℝ) : two ((n:ℝ)*u) = (two u)^n := by
  rw [two,mul_assoc,Real.exp_nat_mul,two]

lemma two_mono {x y : ℝ} (h : x ≤ y) : two x ≤ two y :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h log2_pos.le)

lemma two_lt {x y : ℝ} (h : x < y) : two x < two y :=
  Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right h log2_pos)

lemma two_tends_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℕ => two (-c*(t:ℝ))) atTop (𝓝 0) := by
  have h : two (-c) < 1 := by
    rw [← two_zero]
    exact two_lt (by linarith)
  have he : (fun t : ℕ => two (-c*(t:ℝ))) = fun t : ℕ => (two (-c))^t := by
    funext t
    rw [mul_comm,two_mul_nat]
  rw [he]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (two_pos _).le h

lemma small_root_step : two (-(0.18:ℝ)) < (0.88464:ℝ) := by
  apply lt_of_pow_lt_pow_left₀ 50 (by norm_num)
  rw [← two_mul_nat, show (↑(50:ℕ):ℝ) * (-0.18) = - ↑(9:ℕ) by norm_num,
    two_neg,two_nat]
  norm_num

lemma quarter_weight_step : (5:ℝ)/4 < two 0.325 := by
  refine lt_of_pow_lt_pow_left₀ 40 (two_pos _).le ?_
  rw [← two_mul_nat,show (↑(40:ℕ):ℝ)*0.325 = ↑(13:ℕ) by norm_num,two_nat]
  norm_num

def zeta : ℝ := 1/1000000
def Narrow (m t : ℕ) : Prop := 2 ≤ m ∧ 1000000*m ≤ t
def baseSize (X t m : ℕ) : ℝ := (X:ℝ)*omegaM m^t

lemma Narrow.lt {m t : ℕ} (h : Narrow m t) : m < t := by
  unfold Narrow at h
  omega

lemma Narrow.cap {m t : ℕ} (h : Narrow m t) : (m:ℝ) ≤ zeta*t := by
  have hh : 1000000*(m:ℝ) ≤ t := by exact_mod_cast h.2
  unfold zeta
  linarith

lemma base_lower {m X t : ℕ} (hm : 2 ≤ m) (ht : 0 < t) (htX : t = horizon X) :
    two (0.82*(t:ℝ)) ≤ 2*baseSize X t m := by
  have hu : (2:ℝ)^t ≤ 2*(X:ℝ) := by exact_mod_cast (horizon_bounds ht htX).2.1
  have hw := (small_root_step.trans omega_two.1).le.trans (root_mono (by decide) hm)
  calc
    _ = two (t:ℝ) * two ((t:ℝ)*(-0.18)) := by
      rw [← two_add]
      congr 1
      ring
    _ = (2:ℝ)^t * (two (-0.18))^t := by rw [two_nat,two_mul_nat]
    _ ≤ (2*(X:ℝ))*omegaM m^t :=
      mul_le_mul hu (pow_le_pow_left₀ (two_pos _).le hw t)
        (pow_pos (two_pos _) _).le (by positivity)
    _ = _ := by unfold baseSize; ring

lemma base_pos {m X t : ℕ} (hX : 0 < X) : 0 < baseSize X t m :=
  mul_pos (by exact_mod_cast hX) (pow_pos (root_pos m) t)

/-- A uniform way to absorb the polynomial number of possible cuts. -/
lemma absorb_linear {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t : ℕ in atTop, (t:ℝ)+1 ≤ two (c*t) := by
  let d := c * Real.log 2
  have hd : 0 < d := mul_pos hc log2_pos
  obtain ⟨N,hN⟩ := exists_nat_gt (8/d^2)
  filter_upwards [eventually_ge_atTop (N+1)] with t ht
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have hnt : (N:ℝ) ≤ t := by exact_mod_cast (show N ≤ t by omega)
  have hbig : 8 ≤ (t:ℝ)*d^2 := (div_le_iff₀ (pow_pos hd _)).mp (hN.le.trans hnt)
  calc
    _ ≤ ((t:ℝ)*d/2)^2 := by
      linarith [mul_le_mul_of_nonneg_left hbig (Nat.cast_nonneg t : 0 ≤ (t:ℝ))]
    _ ≤ Real.exp ((↑(2:ℕ):ℝ)*((t:ℝ)*d/2)) := exp_monomial _ (by positivity) _
    _ = _ := by
      unfold two d
      congr 1
      push_cast
      ring

lemma horizon_atTop : Tendsto horizon atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro n
  filter_upwards [eventually_horizon (n:ℝ)] with X hX
  exact_mod_cast hX.le

/-! ## The two ranges K < t/5 and K ≥ t/5 in Lemma 4 -/

def damp (v : Tiles) := (4/5:ℝ)^v.sum * (1/4:ℝ)^v.length

lemma damp_pos (v : Tiles) : 0 < damp v := by unfold damp; positivity

lemma damp_cons (a : ℕ) (v : Tiles) :
    damp (a::v) = ((4/5:ℝ)^a * (1/4)) * damp v := by
  simp only [damp,List.sum_cons,List.length_cons,pow_add,pow_succ]
  ring

lemma damp_single (m : ℕ) :
    (∑ i ∈ Finset.range m, (4/5:ℝ)^(i+1) * (1/4)) = 1-(4/5:ℝ)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

lemma damp_paths (m r : ℕ) : (∑ v ∈ paths m r, damp v) ≤ 1 := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr : r = 0
    · simp [hr,damp]
    rw [sum_paths m (Nat.pos_of_ne_zero hr)]
    calc
      _ ≤ ∑ i ∈ Finset.range m, (4/5:ℝ)^(i+1) * (1/4) := by
        refine Finset.sum_le_sum ?_
        intro i _
        simp only [damp_cons, ← Finset.mul_sum]
        exact mul_le_of_le_one_right (by positivity) (ih _ (by omega))
      _ ≤ _ := by rw [damp_single]; exact sub_le_self _ (by positivity)

lemma packet_damp (m t : ℕ) :
    (∑ z ∈ packets m t, damp z.2) ≤ (m:ℝ)+1 := by
  rw [sum_packets]
  calc
    _ ≤ ∑ _h ∈ Finset.range (m+1), (1:ℝ) := Finset.sum_le_sum fun h _ => damp_paths _ _
    _ = _ := by simp

lemma few_tiles {m t h : ℕ} {v : Tiles} (hm : Narrow m t)
    (hz : (h,v) ∈ packets m t) (hK : 5*v.length < t) :
    1 ≤ two (0.73*(t:ℝ))*damp v := by
  have hc := (packet_cylinder_size hz hm.lt).1
  rw [packet_length hz] at hc
  have hlen : (v.length:ℝ)*5 ≤ t := by
    exact_mod_cast (show v.length*5 ≤ t by omega)
  have hsum : (v.sum:ℝ) ≤ (t:ℝ)+m := by exact_mod_cast (show v.sum ≤ t+m by omega)
  have hcap := hm.cap
  unfold zeta at hcap
  have h : (5/4:ℝ)^v.sum * 4^v.length ≤ two (0.73*(t:ℝ)) := by
    calc
      _ ≤ (two 0.325)^v.sum * (two 2)^v.length := by
        have ht : (4:ℝ) = two 2 := by
          have hh := two_nat 2
          norm_num at hh
          exact hh.symm
        have h4 : (4:ℝ)^v.length = (two 2)^v.length := by rw [ht]
        rw [h4]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
          quarter_weight_step.le _) (pow_pos (two_pos _) _).le
      _ = two ((v.sum:ℝ)*0.325+(v.length:ℝ)*2) := by
        rw [two_add,two_mul_nat,two_mul_nat]
      _ ≤ _ := two_mono (by linarith [(Nat.cast_nonneg t : 0 ≤ (t:ℝ))])
  calc
    _ = ((5/4:ℝ)^v.sum * 4^v.length) * damp v := by
      unfold damp
      rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right h (damp_pos _).le

lemma many_tiles {m t h : ℕ} {v : Tiles} (hm : Narrow m t)
    (hz : (h,v) ∈ packets m t) (hK : t ≤ 5*v.length) :
    1 ≤ two (0.801*(t:ℝ))*packetMass (h,v) := by
  let n := (packetWord (h,v)).length
  have hn : (n:ℝ)+(v.length:ℝ) ≤ (t:ℝ)+m := by
    exact_mod_cast (packet_cylinder_size hz hm.lt).1
  have hk : (t:ℝ) ≤ 5*(v.length:ℝ) := by exact_mod_cast hK
  have hcap := hm.cap
  unfold zeta at hcap
  have h : (2:ℝ)^n ≤ two (0.801*(t:ℝ)) := by
    rw [← two_nat]
    exact two_mono (by linarith [(Nat.cast_nonneg t : 0 ≤ (t:ℝ))])
  change 1 ≤ _ * fair n
  rw [fair, div_pow, one_pow, mul_one_div, one_le_div (by positivity)]
  exact h

theorem packet_count {m t : ℕ} (hm : Narrow m t) :
    ((packets m t).card:ℝ) ≤ two (0.73*(t:ℝ)) * ((m:ℝ)+1) + two (0.801*(t:ℝ)) * 2 := by
  have h₁ : waitingMass m t ≤ 2 := by
    have h := (waiting_scale hm.1 t).2
    have hw := pow_le_one₀ (root_pos m).le
      (root_lt_one (m:=m) (by have := hm.1; omega)).le (n:=t)
    linarith
  calc
    _ = ∑ _z ∈ packets m t, (1:ℝ) := by simp
    _ ≤ ∑ z ∈ packets m t,
        (two (0.73*(t:ℝ))*damp z.2 + two (0.801*(t:ℝ))*packetMass z) := by
      refine Finset.sum_le_sum ?_
      rintro ⟨h,v⟩ hz
      rcases lt_or_ge (5*v.length) t with hK|hK
      · exact (few_tiles hm hz hK).trans (le_add_of_nonneg_right
          (mul_pos (two_pos _) (fair_pos _)).le)
      · exact (many_tiles hm hz hK).trans (le_add_of_nonneg_left
          (mul_pos (two_pos _) (damp_pos _)).le)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hb : (∑ z ∈ packets m t, packetMass z) ≤ 2 := (packet_reference m t).le.trans h₁
      exact add_le_add (mul_le_mul_of_nonneg_left (packet_damp _ _) (two_pos _).le)
        (mul_le_mul_of_nonneg_left hb (two_pos _).le)

lemma packet_error :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, Narrow m (horizon X) →
      ((packets m (horizon X)).card:ℝ) ≤
        6 * two (-0.019*(horizon X:ℝ)) * baseSize X (horizon X) m := by
  filter_upwards [horizon_atTop.eventually (absorb_linear (by norm_num : (0:ℝ) < 0.071))]
    with X hX
  intro m hm
  let t := horizon X
  have ht : 0 < t := Nat.zero_lt_of_lt hm.lt
  have hm' : (m:ℝ) ≤ (t:ℝ) := by exact_mod_cast hm.lt.le
  have hbase := base_lower hm.1 ht (show t=horizon X by rfl)
  have hsmall : (m:ℝ)+1 ≤ two (0.071*(t:ℝ)) := by
    change (t:ℝ)+1 ≤ two (0.071*(t:ℝ)) at hX
    linarith
  calc
    _ ≤ _ := packet_count hm
    _ ≤ two (0.73*(t:ℝ))*two (0.071*(t:ℝ)) + two (0.801*(t:ℝ))*2 :=
      add_le_add (mul_le_mul_of_nonneg_left hsmall (two_pos _).le) le_rfl
    _ = 3 * two (-0.019*(t:ℝ)) * two (0.82*(t:ℝ)) := by
      rw [← two_add, mul_assoc (3:ℝ), ← two_add,
        show 0.73*(t:ℝ)+0.071*t=0.801*t by ring,
        show -0.019*(t:ℝ)+0.82*t=0.801*t by ring]
      ring
    _ ≤ 3 * two (-0.019*(t:ℝ)) * (2*baseSize X t m) :=
      mul_le_mul_of_nonneg_left hbase (mul_pos (by norm_num) (two_pos _)).le
    _ = _ := by change _ = 6 * two (-0.019*(t:ℝ)) * baseSize X t m; ring

/-! ## Uniform normalization. The event is any subset of stopped packets. -/

theorem early_rounding :
    ∀ᶠ X : ℕ in atTop, ∀ a m : ℕ, Narrow m (horizon X) →
      ∀ E : Finset Packet, E ⊆ packets m (horizon X) →
        |((selected a X E).card:ℝ) - X*refMass E| ≤
          6*two (-0.019*(horizon X:ℝ))*baseSize X (horizon X) m := by
  filter_upwards [packet_error] with X he
  intro a m hm E hE
  have hh : (E.card:ℝ) ≤ (packets m (horizon X)).card := by
    exact_mod_cast Finset.card_le_card hE
  exact (event_rounding a X hE).trans (hh.trans (he m hm))

theorem early_B_error :
    ∀ᶠ X : ℕ in atTop, ∀ a m : ℕ, Narrow m (horizon X) →
      |(B a X (horizon X) (m+1):ℝ) - X*waitingMass m (horizon X)| ≤
        6*two (-0.019*(horizon X:ℝ))*baseSize X (horizon X) m := by
  filter_upwards [packet_error] with X he
  intro a m hm
  exact (B_rounding a X m _ (Nat.zero_lt_of_lt hm.lt)).trans (he m hm)

/-- The first assertion of Lemma 4 with uniform constants. -/
theorem early_B :
    ∀ᶠ X : ℕ in atTop, ∀ a m : ℕ, Narrow m (horizon X) →
      baseSize X (horizon X) m / 8 ≤ (B a X (horizon X) (m+1):ℝ) ∧
      (B a X (horizon X) (m+1):ℝ) ≤ 3*baseSize X (horizon X) m := by
  have hdec := (two_tends_zero (show (0:ℝ) < 0.019 by norm_num)).comp horizon_atTop
  have hs : ∀ᶠ X : ℕ in atTop, two (-0.019*(horizon X:ℝ)) < 1/48 :=
    hdec.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/48))
  filter_upwards [early_B_error,hs,eventually_ge_atTop 1] with X he hsmall hX
  intro a m hm
  have hb : 0 < baseSize X (horizon X) m := base_pos hX
  have hh := mul_le_mul_of_nonneg_right hsmall.le hb.le
  obtain ⟨hl,hu⟩ := abs_le.mp (he a m hm)
  obtain ⟨h₁,h₂⟩ := waiting_scale hm.1 (horizon X)
  have hx : (0:ℝ) ≤ X := Nat.cast_nonneg _
  have hl' := mul_le_mul_of_nonneg_left h₁ hx
  have hu' := mul_le_mul_of_nonneg_left h₂ hx
  unfold baseSize at hb hh hl hu ⊢
  constructor <;> linarith

lemma probability_compare {N D U V c W X : ℝ}
    (hc : 0 ≤ c) (hW : 0 < W) (hV : 0 < V) (hU : 0 ≤ U) (hUV : U ≤ V)
    (hD : W/8 ≤ D) (hn : |N-X*U| ≤ c*W) (hd : |D-X*V| ≤ c*W) :
    |N/D-U/V| ≤ 16*c := by
  have hpos : 0 < D := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp hn).1 hV.le
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp hn).2 hV.le
  have h₃ := mul_le_mul_of_nonneg_right (abs_le.mp hd).1 hU
  have h₄ := mul_le_mul_of_nonneg_right (abs_le.mp hd).2 hU
  have h₅ := mul_le_mul_of_nonneg_left hUV (mul_nonneg hc hW.le)
  have h₆ := mul_le_mul_of_nonneg_right hD (mul_nonneg hc hV.le)
  rw [div_sub_div N U hpos.ne' hV.ne', abs_div, abs_of_pos (mul_pos hpos hV),
    div_le_iff₀ (mul_pos hpos hV)]
  apply abs_le.mpr
  constructor <;> linarith

/-- The initial-time packet law, a restricted range of (11) and (12).
    This is a total variation estimate on the finite packet space at t=L
    when 2 ≤ m ≤ 10⁻⁶ L.  No longer time range is claimed here. -/
theorem early_packet_law :
    ∀ᶠ X : ℕ in atTop, ∀ a m : ℕ, Narrow m (horizon X) →
      ∀ E : Finset Packet, E ⊆ packets m (horizon X) →
      |((selected a X E).card:ℝ) / B a X (horizon X) (m+1) -
        refMass E / waitingMass m (horizon X)| ≤ 96*two (-0.019*(horizon X:ℝ)) := by
  filter_upwards [early_B,early_B_error,early_rounding,eventually_ge_atTop 1]
    with X hB he hr hX
  intro a m hm E hE
  have hp := root_pos m
  have hW : 0 < baseSize X (horizon X) m := base_pos hX
  have hV : 0 < waitingMass m (horizon X) :=
    lt_of_lt_of_le (by positivity) (waiting_scale hm.1 _).1
  have hU : 0 ≤ refMass E := Finset.sum_nonneg fun z _ => (fair_pos _).le
  have hUV : refMass E ≤ waitingMass m (horizon X) := by
    rw [← packet_reference]
    exact Finset.sum_le_sum_of_subset_of_nonneg hE (fun z _ _ => (fair_pos _).le)
  have hc := mul_nonneg (show (0:ℝ) ≤ 6 by norm_num)
    (two_pos (-0.019*(horizon X:ℝ))).le
  exact (probability_compare hc hW hV hU hUV (hB a m hm).1 (hr a m hm E hE)
    (he a m hm)).trans_eq (by ring)

end Hailstone
end

/-! # 07 · Concentration.lean -/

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

/-! # 08 · Growth.lean -/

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

/-! # 09 · Band.lean -/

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

/-! # 10 · Clusters.lean -/

/-!
# Maximal runs and the peak valuation in §§14–20
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.
Threshold m means a hit at level 2^(m+1). The endpoint t is included.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

def valuation (x : ℕ) := padicValNat 2 x
def peak (t x : ℕ) : ℕ := (Finset.range (t+1)).sup fun j => valuation (C^[j] x)

def clusterStart (m x : ℕ) : ℕ → Prop
  | 0 => 2^(m+1) ∣ x
  | j+1 => 2^(m+1) ∣ C^[j+1] x ∧ ¬ 2^(m+1) ∣ C^[j] x

def clusters (m t x : ℕ) :=
  ((Finset.range (t+1)).filter (clusterStart m x)).card

def weightedCount (a X t m : ℕ) (u : ℝ) : ℝ :=
  ∑ x ∈ survivors a X t, u^clusters m t x

def survivorPGF (a X t m : ℕ) (u : ℝ) : ℝ :=
  weightedCount a X t m u / (survivors a X t).card

def lowPeaks (a X t m : ℕ) :=
  (survivors a X t).filter fun x => peak t x ≤ m

def lowProbability (a X t m : ℕ) : ℝ :=
  ((lowPeaks a X t m).card:ℝ) / (survivors a X t).card

lemma valuation_iff {x : ℕ} (hx : 0 < x) (k : ℕ) :
    2^k ∣ x ↔ k ≤ valuation x := padicValNat_dvd_iff_le hx.ne'

lemma peak_iff {x : ℕ} (hx : 0 < x) (m t : ℕ) :
    peak t x ≤ m ↔ ¬ Hit (m+1) t x := by
  rw [peak,Finset.sup_le_iff]
  constructor
  · rintro h ⟨j,hj,hd⟩
    have hl := (valuation_iff (iterate_pos hx j) _).mp hd
    have hu := h j (Finset.mem_range.mpr (by omega))
    omega
  · intro h j hj
    have ht := Finset.mem_range.mp hj
    by_contra! hu
    exact h ⟨j,by omega,(valuation_iff (iterate_pos hx j) _).mpr hu⟩

lemma cluster_start_iff (m j x : ℕ) :
    clusterStart m x (j+1) ↔ Trigger (m+1) (C^[j] x) := by
  rw [clusterStart,Function.iterate_succ_apply',Trigger]
  let y := C^[j] x
  change (2^(m+1) ∣ C y ∧ ¬ 2^(m+1) ∣ y) ↔ (bit y = true ∧ 2^(m+1) ∣ C y)
  constructor
  · rintro ⟨hd,hn⟩
    refine ⟨?_,hd⟩
    cases hb : bit y with
    | true => rfl
    | false =>
      have he : 2*C y = y := by rw [(when_zero hb).2.2,(when_zero hb).2.1]
      exact False.elim (hn (hd.trans ⟨2,by rw [mul_comm];exact he.symm⟩))
  · rintro ⟨hb,hd⟩
    refine ⟨hd,?_⟩
    intro h
    have h₂ : 2 ∣ y := (Nat.pow_dvd_pow 2 (by omega : 1 ≤ m+1)).trans h
    exact (when_one hb).1 (Nat.mod_eq_zero_of_dvd h₂)

/-- A hit at time zero starts one run. Every subsequent run begins with
    an odd trigger, even if several halvings remain divisible. -/
lemma cluster_count (m t x : ℕ) :
    (clusters m t x:ℝ) = J (m+1) t x + flag (2^(m+1) ∣ x) := by
  have hs : (clusters m t x:ℝ) =
      ∑ j ∈ Finset.range (t+1), flag (clusterStart m x j) := by
    unfold clusters flag
    rw [Finset.sum_boole]
  rw [hs,Finset.sum_range_succ',J]
  simp only [cluster_start_iff]
  rw [clusterStart]

lemma survivor_odd {t x : ℕ} (ht : 0 < t) (hx : 0 < x) (hd : NoDrop t x) :
    bit x = true := by
  have h : x ≤ C x := hd 1 ht
  cases hb : bit x with
  | true => rfl
  | false =>
    have he : 2*C x = x := by rw [(when_zero hb).2.2,(when_zero hb).2.1]
    omega

lemma clusters_on_survivors {t x : ℕ} (ht : 0 < t) (hx : 0 < x) (hd : NoDrop t x)
    (m : ℕ) : (clusters m t x:ℝ) = J (m+1) t x := by
  have hu := survivor_odd ht hx hd
  have hn : ¬ 2^(m+1) ∣ x := by
    intro h
    have h₂ : 2 ∣ x := (Nat.pow_dvd_pow 2 (by omega : 1 ≤ m+1)).trans h
    exact (when_one hu).1 (Nat.mod_eq_zero_of_dvd h₂)
  rw [cluster_count,flag,if_neg hn,add_zero]

lemma cluster_zero_iff (m t x : ℕ) :
    clusters m t x = 0 ↔ ¬ Hit (m+1) t x := by
  rw [clusters,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro he hhit
    let S := (Finset.range (t+1)).filter (fun j => 2^(m+1) ∣ C^[j] x)
    have hs : S.Nonempty := by
      obtain ⟨j,hj,hd⟩ := hhit
      exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hd⟩⟩
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S id hs
    obtain ⟨hit,hd⟩ := Finset.mem_filter.mp hi
    apply he i
    refine Finset.mem_filter.mpr ⟨hit,?_⟩
    cases i with
    | zero => exact hd
    | succ j =>
      refine ⟨hd,?_⟩
      intro hh
      have hj : j ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hit; omega),hh⟩
      have hbad : j+1 ≤ j := hmin j hj
      omega
  · intro hn j hj
    obtain ⟨hr,hb⟩ := Finset.mem_filter.mp hj
    have hl := Finset.mem_range.mp hr
    apply hn
    refine ⟨j,by omega,?_⟩
    cases j with
    | zero => exact hb
    | succ j => exact hb.1

theorem clusters_iff_peak {x : ℕ} (hx : 0 < x) (m t : ℕ) :
    clusters m t x = 0 ↔ peak t x ≤ m :=
  (cluster_zero_iff _ _ _).trans (peak_iff hx m t).symm

lemma surviving_start_pos {a X t x : ℕ} (ha : 0 < a) (hx : x ∈ survivors a X t) :
    0 < x := ha.trans_le (mem_interval.mp (Finset.mem_filter.mp hx).1).1

lemma peaks_eq_misses {a : ℕ} (ha : 0 < a) (X t m : ℕ) :
    lowPeaks a X t m = misses a X t (m+1) := by
  ext x
  simp only [lowPeaks,misses,Finset.mem_filter]
  constructor
  · rintro ⟨hx,h⟩; exact ⟨hx,(peak_iff (surviving_start_pos ha hx) _ _).mp h⟩
  · rintro ⟨hx,h⟩; exact ⟨hx,(peak_iff (surviving_start_pos ha hx) _ _).mpr h⟩

lemma weighted_zero {a : ℕ} (ha : 0 < a) (X t m : ℕ) :
    weightedCount a X t m 0 = ((lowPeaks a X t m).card:ℝ) := by
  unfold weightedCount lowPeaks
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have he := clusters_iff_peak (surviving_start_pos ha hx) m t
  by_cases h : peak t x ≤ m
  · rw [if_pos h,he.mpr h,pow_zero]
  · rw [if_neg h,zero_pow (mt he.mp h)]

lemma weighted_one (a X t m : ℕ) :
    weightedCount a X t m 1 = ((survivors a X t).card:ℝ) := by simp [weightedCount]

lemma pgf_zero {a : ℕ} (ha : 0 < a) (X t m : ℕ) :
    survivorPGF a X t m 0 = lowProbability a X t m := by
  rw [survivorPGF,weighted_zero ha,lowProbability]

/-- Direct lower side of the first maximum law (46) at t=L. This
    conclusion already follows from Theorem 1 without a Poisson limit. -/
theorem peak_lower_window (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ a m : ℕ, 0 < a →
      ((m:ℝ)+1) ≤ (1-ε)*Real.logb (1/q) (horizon X:ℝ) →
      lowProbability a X (horizon X) m < δ := by
  obtain ⟨N,hN⟩ := hailstone_uniform ε hε hε1 δ hδ
  refine ⟨N,?_⟩
  intro X hX a m ha hm
  obtain ⟨hp,hu⟩ := hN X hX a (m+1) ha (Nat.succ_pos _)
    (by rw [Nat.cast_succ];exact hm)
  have hd : 0 < ((survivors a X (horizon X)).card:ℝ) := by exact_mod_cast hp
  rw [gap_identity (k:=m+1) hd] at hu
  rw [lowProbability,peaks_eq_misses ha]
  exact hu

end Hailstone
end

/-! # 11 · CriticalRoot.lean -/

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

/-! # 12 · Positive.lean -/

/-!
# Positive paths, probability generating functions, and Theorem 16
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.

The finite reference sums are defined explicitly below. The two difficult
asymptotic inputs are exposed as arguments, never installed as axioms.
The last section gives the exact scope of the resulting implications.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

def cStar := 1 + 1/theta
def aStar := theta / (1+theta)
def peakScale := 1 / Real.logb 2 (1/q)

def tileWeight (m : ℕ) (u : ℝ) (a : ℕ) : ℝ := if a ≤ m then 1 else u
def prefixWeight (m : ℕ) (u : ℝ) (v : Tiles) := (v.map (tileWeight m u)).prod
def tileHeight (v : Tiles) := theta*(v.length:ℝ) - v.sum
def terminalBits (d : ℕ) := max 1 (d-1)

/-- Half of W(d) from (49). The factor 1/2 is the probability of
    starting odd and is incorporated exactly once in positiveRef. -/
def endMass (m d : ℕ) (u : ℝ) :=
  let b := terminalBits d
  if b ≤ m then fair b - (1-u)*fair (m+1) else u*fair b

def LinearPositive (v : Tiles) (t : ℕ) : Prop :=
  (∀ i : ℕ, 0 < i → i ≤ v.length → 0 < tileHeight (v.take i)) ∧
  (t:ℝ) < (1+theta)*((v.length:ℝ)+1)

/-- All positive-length lists of exactly l entries, each at most t. -/
def tileLists (t : ℕ) : ℕ → Finset Tiles
  | 0 => {[]}
  | l+1 => (Finset.range t).biUnion fun i =>
      (tileLists t l).image (List.cons (i+1))

lemma tileLists_iff (t l : ℕ) (v : Tiles) :
    v ∈ tileLists t l ↔ v.length = l ∧ ∀ a ∈ v, 1 ≤ a ∧ a ≤ t := by
  induction l generalizing v with
  | zero =>
    cases v <;> simp [tileLists]
  | succ l ih =>
    rw [tileLists,Finset.mem_biUnion]
    constructor
    · rintro ⟨i,hi,hv⟩
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hl,ha⟩ := (ih w).mp hw
      have hi' := Finset.mem_range.mp hi
      rw [List.length_cons,hl]
      refine ⟨rfl,?_⟩
      intro a h
      rcases List.mem_cons.mp h with he|he
      · omega
      · exact ha a he
    · cases v with
      | nil => simp
      | cons a v =>
        rintro ⟨hl,ha⟩
        have h₁ := ha a (List.mem_cons_self ..)
        have hv : v ∈ tileLists t l := (ih v).mpr ⟨by simpa using hl,
          fun b hb => ha b (List.mem_cons_of_mem _ hb)⟩
        cases a with
        | zero => omega
        | succ i =>
          exact ⟨i, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩

def terminalLists (t : ℕ) : Finset Tiles :=
  ((Finset.range t).biUnion (tileLists t)).filter fun v =>
    duration v < t ∧ LinearPositive v t

lemma mem_terminalLists (t : ℕ) (v : Tiles) :
    v ∈ terminalLists t ↔ (∀ a ∈ v, 1 ≤ a ∧ a ≤ t) ∧
      duration v < t ∧ LinearPositive v t := by
  rw [terminalLists,Finset.mem_filter,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨l,_,hv⟩,hd,hp⟩
    exact ⟨((tileLists_iff _ _ _).mp hv).2,hd,hp⟩
  · rintro ⟨hv,hd,hp⟩
    exact ⟨⟨v.length,Finset.mem_range.mpr (by unfold duration at hd; omega),
      (tileLists_iff _ _ _).mpr ⟨rfl,hv⟩⟩,hd,hp⟩

/-- The finite version of d_{m,u}(t), before tilting the complete paths. -/
def positiveRef (m t : ℕ) (u : ℝ) : ℝ :=
  ∑ v ∈ terminalLists t, fair v.sum * prefixWeight m u v * endMass m (t-duration v) u

lemma unit_weight (m : ℕ) (v : Tiles) : prefixWeight m 1 v = 1 := by
  induction v with
  | nil => simp [prefixWeight]
  | cons a v ih =>
    have he : prefixWeight m 1 (a::v) = tileWeight m 1 a * prefixWeight m 1 v := by
      simp [prefixWeight]
    rw [he,ih]
    simp [tileWeight]

lemma endMass_one (m d : ℕ) : endMass m d 1 = fair (terminalBits d) := by
  simp [endMass]

lemma reference_free (m t : ℕ) :
    positiveRef m t 1 = ∑ v ∈ terminalLists t, fair v.sum * fair (terminalBits (t-duration v)) := by
  simp [positiveRef,unit_weight,endMass_one]

lemma endMass_formula {d m : ℕ} (u : ℝ) :
    endMass m d u =
      fair (terminalBits d) - (1-u)*fair (max (terminalBits d) (m+1)) := by
  by_cases h : terminalBits d ≤ m
  · simp [endMass,h,max_eq_right (show terminalBits d ≤ m+1 by omega)]
  · simp only [endMass,if_neg h,max_eq_left (show m+1 ≤ terminalBits d by omega)]
    ring

lemma endMass_bounds {d m : ℕ} {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hb : terminalBits d ≤ m) :
    fair (terminalBits d)/2 ≤ endMass m d u ∧ endMass m d u ≤ fair (terminalBits d) := by
  have hle : fair m ≤ fair (terminalBits d) :=
    pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hb
  have h₁ := mul_nonneg hu (fair_pos m).le
  have h₂ := mul_nonneg (sub_nonneg.mpr hu') (fair_pos m).le
  simp only [endMass,if_pos hb,fair_succ m]
  constructor <;> linarith

lemma terminal_budget {v : Tiles} {t : ℕ} (hv : v ∈ terminalLists t) :
    let b := terminalBits (t-duration v)
    (v.sum:ℝ)+b ≤ aStar*t+2 := by
  obtain ⟨_,hd,hp⟩ := (mem_terminalLists t v).mp hv
  have h₀ : v.sum + terminalBits (t-duration v) + v.length ≤ t := by
    unfold duration at *
    unfold terminalBits
    omega
  have h₁ : (v.sum:ℝ)+terminalBits (t-duration v)+v.length ≤ (t:ℝ) := by exact_mod_cast h₀
  have h₂ : (t:ℝ)/(1+theta) < (v.length:ℝ)+1 := by
    rw [div_lt_iff₀ (by linarith [theta_pos] : 0 < 1+theta),mul_comm]
    exact hp.2
  have he : aStar*(t:ℝ) = t - (t:ℝ)/(1+theta) := by
    have hθ : 0 < 1+theta := by linarith [theta_pos]
    unfold aStar
    field_simp <;> ring
  change (v.sum:ℝ)+terminalBits (t-duration v) ≤ aStar*(t:ℝ)+2
  linarith

/-! ## Change of weights in (51). Keep the terminal path explicit
instead of grouping equal heights into the atoms of U_l. -/

def critProb (m : ℕ) (u : ℝ) (a : ℕ) :=
  tileWeight m u a * rootZ m u ^ a / partitionZ m u (rootZ m u)

def critPath (m : ℕ) (u : ℝ) (v : Tiles) :=
  (v.map (critProb m u)).prod

lemma critPath_eq (m : ℕ) (u : ℝ) (v : Tiles) :
    critPath m u v = prefixWeight m u v * rootZ m u ^ v.sum /
      partitionZ m u (rootZ m u)^v.length := by
  induction v with
  | nil => simp [critPath,prefixWeight]
  | cons a v ih =>
    have he : critPath m u (a::v) = critProb m u a * critPath m u v := by simp [critPath]
    have hw : prefixWeight m u (a::v) = tileWeight m u a * prefixWeight m u v := by
      simp [prefixWeight]
    rw [he,hw,ih,critProb,List.sum_cons,List.length_cons,pow_add,pow_succ]
    ring

lemma crit_prefactor {m : ℕ} {u : ℝ} (ha : Admissible m u) (v : Tiles) :
    criticalR m u ^ duration v * Real.exp (-kappa m u * tileHeight v) =
      partitionZ m u (rootZ m u)^v.length / (2*rootZ m u)^v.sum := by
  let z := rootZ m u
  let P := partitionZ m u z
  have hp : 0 < P := criticalZ_pos ha
  have hz : 0 < z := (critical_spec ha).1
  have hr := criticalR_pos m u
  have he : 0 < 2*z := by positivity
  have hθ : 0 < 1+theta := by linarith [theta_pos]
  have hk : kappa m u = -(Real.log (2*z)+Real.log P)/(1+theta) := by
    change -Real.log (2*z*P)/(1+theta) = _
    rw [Real.log_mul he.ne' hp.ne']
  have hR : Real.log (criticalR m u) =
      (Real.log P - theta*Real.log (2*z))/(1+theta) := Real.log_exp _
  change criticalR m u ^ duration v * Real.exp (-kappa m u * tileHeight v) =
      P^v.length / (2*z)^v.sum
  apply Real.log_injOn_pos
  · exact (show 0 < criticalR m u ^ duration v *
      Real.exp (-kappa m u * tileHeight v) by positivity)
  · exact (show 0 < P^v.length / (2*z)^v.sum by positivity)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp,
    Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    hk,hR,duration,tileHeight,Nat.cast_add]
  field_simp <;> ring

lemma crit_tilt {m : ℕ} {u : ℝ} (ha : Admissible m u) (v : Tiles) :
    fair v.sum * prefixWeight m u v =
      criticalR m u ^ duration v * Real.exp (-kappa m u * tileHeight v) * critPath m u v := by
  have hz := (critical_spec ha).1
  have hp := criticalZ_pos ha
  rw [crit_prefactor ha,critPath_eq,fair,div_pow,one_pow,mul_pow]
  field_simp <;> ring

theorem paper_eq_fifty_one {m : ℕ} {u : ℝ} (ha : Admissible m u) (t : ℕ) :
    positiveRef m t u / criticalR m u ^ t =
    ∑ v ∈ terminalLists t,
      endMass m (t-duration v) u / criticalR m u^(t-duration v) *
        Real.exp (-kappa m u*tileHeight v) * critPath m u v := by
  rw [positiveRef,Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro v hv
  have hd := (mem_terminalLists t v).mp hv
  have hr := criticalR_pos m u
  have he : criticalR m u^t = criticalR m u^duration v * criticalR m u^(t-duration v) := by
    rw [← pow_add,Nat.add_sub_of_le hd.2.1.le]
  rw [crit_tilt ha,he]
  field_simp <;> ring

/-- Corresponding mean of the Poisson law in the manuscript. -/
def intensity (t m : ℕ) : ℝ := (t:ℝ)*q^m/(1+theta)

/-- The part of (53) used at one admissible sequence of parameters.
    It is a hypothesis of the limit argument below, not a proved lemma here. -/
def ReferenceRatio (t m : ℕ → ℕ) : Prop :=
  ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    Tendsto (fun X => (positiveRef (m X) (t X) u / positiveRef (m X) (t X) 1) /
      (criticalR (m X) u/R)^(t X)) atTop (𝓝 1)

/-- The part of (62) used at the same sequence. The case u = 1
    supplies the normalizing size of the no-descent set. -/
def WeightedTransfer (a t m : ℕ → ℕ) : Prop :=
  ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    Tendsto (fun X => weightedCount (a X) X (t X) (m X) u /
      ((X:ℝ)*positiveRef (m X) (t X) u)) atTop (𝓝 1)

lemma cap_to_infinity {t m : ℕ → ℕ} {L : ℝ} (ht : Tendsto t atTop atTop)
    (hi : Tendsto (fun X => intensity (t X) (m X)) atTop (𝓝 L)) :
    Tendsto m atTop atTop := by
  have ht' : Tendsto (fun X => (t X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  have h0 := (hi.mul_const (1+theta)).div_atTop ht'
  have hq : Tendsto (fun X => q^(m X)) atTop (𝓝 0) := by
    refine h0.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with X hX
    have hp : 0 < (t X:ℝ) := by exact_mod_cast hX
    have hθ : 0 < 1+theta := by linarith [theta_pos]
    change intensity (t X) (m X)*(1+theta)/(t X:ℝ) = q^(m X)
    unfold intensity
    field_simp <;> ring
  refine tendsto_atTop.2 ?_
  intro n
  filter_upwards [hq.eventually (gt_mem_nhds (pow_pos q_pos n))] with X hX
  by_contra! h
  exact (not_lt_of_ge (pow_le_pow_of_le_one q_pos.le q_lt_one.le h.le)) hX

lemma power_to_pgf {t m : ℕ → ℕ} {L u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (ht : Tendsto t atTop atTop)
    (hi : Tendsto (fun X => intensity (t X) (m X)) atTop (𝓝 L)) :
    Tendsto (fun X => (criticalR (m X) u/R)^(t X)) atTop (𝓝 (Real.exp (L*(u-1)))) := by
  have hm := cap_to_infinity ht hi
  let err : ℕ → ℝ := fun X =>
    (t X:ℝ)*Real.log (criticalR (m X) u/R) - intensity (t X) (m X)*(u-1)
  have hq := (tendsto_pow_const_mul_const_pow_of_lt_one 2 q_pos.le q_lt_one).comp hm
  have hlim : Tendsto (fun X =>
      64 * (intensity (t X) (m X)*(1+theta)) * ((m X:ℝ)^2*q^(m X))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      (((hi.mul_const (1+theta)).const_mul 64).mul hq)
  have herror : Tendsto (fun X => |err X|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun X => abs_nonneg _) ?_ hlim
    filter_upwards [hm.eventually critical_log_expansion, hm.eventually (eventually_ge_atTop 3)]
      with X hex hX
    have hb := hex u ⟨hX,hu,hu'⟩
    have he : err X = (t X:ℝ)*(Real.log (criticalR (m X) u/R) +
        (1-u)*q^(m X)/(1+theta)) := by unfold err intensity; ring
    have hθ : 0 < 1+theta := by linarith [theta_pos]
    rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg (t X) : 0 ≤ (t X:ℝ))]
    refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans_eq ?_
    rw [intensity,div_mul_cancel₀ _ hθ.ne']
    ring
  have he : Tendsto err atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [herror.eventually (gt_mem_nhds hδ)] with X hX
    rw [Real.dist_eq,sub_zero]
    exact hX
  have hlog : Tendsto (fun X => (t X:ℝ)*Real.log (criticalR (m X) u/R))
      atTop (𝓝 (L*(u-1))) := by
    simpa only [err,sub_add_cancel,zero_add] using he.add (hi.mul_const (u-1))
  have huExp := hlog.rexp
  refine huExp.congr' (Eventually.of_forall fun X => ?_)
  change Real.exp ((t X:ℝ)*Real.log (criticalR (m X) u/R)) = _
  rw [Real.exp_nat_mul,Real.exp_log (div_pos (criticalR_pos _ _) R_pos)]

/-! ## Passing to conditional probabilities -/

lemma ratio_algebra {x A B₁ d e r : ℝ}
    (hA : A/(x*d) ≠ 0) (hB : B₁/(x*e) ≠ 0) (hr : r ≠ 0) :
    (A/(x*d))/(B₁/(x*e)) * ((d/e)/r) = (A/B₁)/r := by
  have hx : x ≠ 0 := by intro h; simp [h] at hA
  have hd : d ≠ 0 := by intro h; simp [h] at hA
  have he : e ≠ 0 := by intro h; simp [h] at hB
  have hb : B₁ ≠ 0 := by intro h; simp [h] at hB
  field_simp <;> ring

/-- The ratio in the first displayed formula of the proof of Theorem 16.
    Both independent hypotheses have their finite-sample definitions above. -/
theorem pgf_relative {a t m : ℕ → ℕ} (h53 : ReferenceRatio t m)
    (h62 : WeightedTransfer a t m) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Tendsto (fun X => survivorPGF (a X) X (t X) (m X) u /
      (criticalR (m X) u/R)^(t X)) atTop (𝓝 1) := by
  have h₁ := h62 u hu hu'
  have h₂ := h62 1 zero_le_one le_rfl
  have h₃ := h53 u hu hu'
  have hh := (h₁.div h₂ one_ne_zero).mul h₃
  rw [div_one, one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [h₁.eventually_ne one_ne_zero,h₂.eventually_ne one_ne_zero] with X ha hb
  have hr := (pow_pos (div_pos (criticalR_pos (m X) u) R_pos) (t X)).ne'
  have he := ratio_algebra ha hb hr
  rw [weighted_one] at he
  exact he

theorem pgf_limit_of_inputs {a t m : ℕ → ℕ} {L : ℝ}
    (ht : Tendsto t atTop atTop)
    (hi : Tendsto (fun X => intensity (t X) (m X)) atTop (𝓝 L))
    (h53 : ReferenceRatio t m) (h62 : WeightedTransfer a t m)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Tendsto (fun X => survivorPGF (a X) X (t X) (m X) u) atTop (𝓝 (Real.exp (L*(u-1)))) := by
  have hh := (pgf_relative h53 h62 hu hu').mul (power_to_pgf hu hu' ht hi)
  rw [one_mul] at hh
  refine hh.congr' (Eventually.of_forall fun X => ?_)
  exact div_mul_cancel₀ _ (pow_pos (div_pos (criticalR_pos _ _) R_pos) _).ne'

/-- Equation (45), explicitly conditional on the two asymptotic inputs. -/
theorem peak_limit_of_inputs {a t m : ℕ → ℕ} {L : ℝ}
    (ha : ∀ X, 0 < a X) (ht : Tendsto t atTop atTop)
    (hi : Tendsto (fun X => intensity (t X) (m X)) atTop (𝓝 L))
    (h53 : ReferenceRatio t m) (h62 : WeightedTransfer a t m) :
    Tendsto (fun X => lowProbability (a X) X (t X) (m X)) atTop (𝓝 (Real.exp (-L))) := by
  have hh := pgf_limit_of_inputs ht hi h53 h62 (u:=0) le_rfl zero_le_one
  rw [show L*((0:ℝ)-1) = -L by ring] at hh
  exact hh.congr' (Eventually.of_forall fun X => pgf_zero (ha X) _ _ _)

/-- Probability mass at a fixed number of clusters. -/
def atom (E : Finset ℕ) (f : ℕ → ℕ) (j : ℕ) : ℝ :=
  ((E.filter (fun x => f x = j)).card:ℝ) / E.card

def generating (E : Finset ℕ) (f : ℕ → ℕ) (u : ℝ) : ℝ :=
  (∑ x ∈ E, u^(f x)) / E.card

def partialGF (p₀ : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, p₀ j * u^j

def poissonAtom (L : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-L) * L^j / (j.factorial:ℝ)

lemma partialGF_succ (p₀ : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    partialGF p₀ (n+1) u = partialGF p₀ n u + p₀ n*u^n :=
  Finset.sum_range_succ _ _

lemma partialGF_finite (E : Finset ℕ) (f : ℕ → ℕ) (n : ℕ) (u : ℝ) :
    partialGF (atom E f) n u =
      (∑ x ∈ E, if f x < n then u^(f x) else 0) / E.card := by
  have h (j : ℕ) : atom E f j * u^j =
      (∑ x ∈ E, if f x = j then u^j else 0) / E.card := by
    rw [atom,div_mul_eq_mul_div,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  unfold partialGF
  simp only [h, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_range]

lemma generating_tail (E : Finset ℕ) (f : ℕ → ℕ) (n : ℕ)
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    |generating E f u - partialGF (atom E f) n u| ≤ u^n := by
  rw [generating,partialGF_finite,← sub_div,← Finset.sum_sub_distrib]
  by_cases hE : E.card = 0
  · rw [hE,Nat.cast_zero,div_zero,abs_zero]
    exact (pow_pos hu n).le
  have he : 0 < (E.card:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hE)
  rw [abs_div,abs_of_pos he,div_le_iff₀ he]
  calc
    _ ≤ ∑ x ∈ E, |u^(f x) - (if f x < n then u^(f x) else 0)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ E, u^n := by
      refine Finset.sum_le_sum ?_
      intro x _
      by_cases h : f x < n
      · rw [if_pos h,sub_self,abs_zero]; exact (pow_pos hu n).le
      · rw [if_neg h,sub_zero,abs_of_pos (pow_pos hu _)]
        exact pow_le_pow_of_le_one hu.le hu' (le_of_not_gt h)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

/-! ## Extracting a Poisson law from a probability generating function -/

def remainderC (L : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-L)*L^n * (n.succ / (n.factorial * n) : ℝ)

lemma poisson_tail {L u : ℝ} (hL : 0 ≤ L) (hu : 0 < u) (hs : L*u ≤ 1)
    {n : ℕ} (hn : 0 < n) :
    |Real.exp (L*(u-1)) - partialGF (poissonAtom L) n u| ≤ remainderC L n * u^n := by
  have hpos := mul_nonneg hL hu.le
  have h := Real.exp_bound (x:=L*u) (by rw [abs_of_nonneg hpos];exact hs) hn
  rw [abs_of_nonneg hpos] at h
  have he : partialGF (poissonAtom L) n u =
      Real.exp (-L) * ∑ j ∈ Finset.range n, (L*u)^j / (j.factorial:ℝ) := by
    rw [partialGF,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [poissonAtom,mul_pow]
    ring
  rw [he,show L*(u-1) = -L+L*u by ring,Real.exp_add,← mul_sub,abs_mul,
    abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans_eq ?_
  rw [remainderC,mul_pow]
  ring

lemma small_argument {L δ D : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) (hD : 0 ≤ D) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ L*u ≤ 1 ∧ (1+D)*u ≤ δ/4 := by
  let u := min (1/(1+L)) (δ/(4*(1+D)))
  have hu : 0 < u := lt_min (by positivity) (by positivity)
  have h₁ : u*(1+L) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have h₂ : u*(4*(1+D)) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact ⟨u,hu,by linarith [mul_nonneg hL hu.le],by linarith,by linarith⟩

/-- No analytic continuation is used. For the nth coefficient, first
    remove the first n terms using induction. Bound both remainders at
    a small positive real argument, then divide by its nth power. -/
theorem coefficients_from_pgf (E : ℕ → Finset ℕ) (f : ℕ → ℕ → ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ u : ℝ, 0 < u → u ≤ 1 →
      Tendsto (fun X => generating (E X) (f X) u) atTop (𝓝 (Real.exp (L*(u-1))))) (n : ℕ) :
    Tendsto (fun X => atom (E X) (f X) n) atTop (𝓝 (poissonAtom L n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    let D := remainderC L (n+1)
    have hD : 0 ≤ D := by unfold D remainderC; positivity
    obtain ⟨u,hu,hu',hs,hδu⟩ := small_argument hL hδ hD
    have hp : Tendsto (fun X => partialGF (atom (E X) (f X)) n u)
        atTop (𝓝 (partialGF (poissonAtom L) n u)) := by
      unfold partialGF
      refine tendsto_finset_sum _ fun j hj => ?_
      exact (ih j (Finset.mem_range.mp hj)).mul_const _
    have hh := (hg u hu hu').sub hp
    have hscale := pow_pos hu n
    have hbd := mul_le_mul_of_nonneg_right hδu hscale.le
    have hpos := mul_pos hδ hscale
    have he := Metric.tendsto_nhds.mp hh (δ*u^n/2) (by positivity)
    filter_upwards [he] with X hX
    rw [Real.dist_eq] at hX
    have h₁ := generating_tail (E X) (f X) (n+1) hu hu'
    have h₂ := poisson_tail hL hu hs (Nat.succ_pos n)
    rw [partialGF_succ,pow_succ] at h₁
    rw [partialGF_succ,pow_succ] at h₂
    change |Real.exp (L*(u-1)) - (partialGF (poissonAtom L) n u + poissonAtom L n*u^n)| ≤
      D*(u^n*u) at h₂
    obtain ⟨hl,hr⟩ := abs_lt.mp hX
    obtain ⟨ha,hb⟩ := abs_le.mp h₁
    obtain ⟨hc,hd⟩ := abs_le.mp h₂
    rw [Real.dist_eq,abs_lt]
    constructor <;> refine lt_of_mul_lt_mul_right ?_ hscale.le <;>
      linarith only [hbd,hpos,hl,hr,ha,hb,hc,hd]

/-- The mass at each integer n converges to exp(-L) L^n/n!.
    The two arguments h53 and h62 are explicit inputs from later sections. -/
theorem poisson_of_inputs {a t m : ℕ → ℕ} {L : ℝ} (hL : 0 ≤ L)
    (ht : Tendsto t atTop atTop)
    (hi : Tendsto (fun X => intensity (t X) (m X)) atTop (𝓝 L))
    (h53 : ReferenceRatio t m) (h62 : WeightedTransfer a t m) (n : ℕ) :
    Tendsto (fun X => atom (survivors (a X) X (t X)) (clusters (m X) (t X)) n)
      atTop (𝓝 (poissonAtom L n)) :=
  coefficients_from_pgf (fun X => survivors (a X) X (t X)) (fun X => clusters (m X) (t X))
    hL (fun _ hu hu' => pgf_limit_of_inputs ht hi h53 h62 hu.le hu') n

end Hailstone
end

/-! # 13 · Peaks.lean -/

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

/-! # 14 · Terminal.lean -/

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

/-! # 15 · LinearCount.lean -/

/-!
# Theorem 18, part II: count the linear condition by cylinders.
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

def cyl (a X : ℕ) (v : Tiles) (b : ℕ) :=
  fiber a X (withEnd v b).length (withEnd v b)

def terminalCyl (a X t : ℕ) (v : Tiles) := cyl a X v (lastBits t v)

def linearWeight (a X t m : ℕ) (u : ℝ) : ℝ :=
  ∑ x ∈ linearSet a X t, u^clusters m t x

def cylWeight (a X t m : ℕ) (u : ℝ) (v : Tiles) : ℝ :=
  ∑ x ∈ terminalCyl a X t v, u^clusters m t x

def refTerm (m t : ℕ) (u : ℝ) (v : Tiles) :=
  fair v.sum * prefixWeight m u v * endMass m (t-duration v) u

lemma mem_cyl {a X x b : ℕ} {v : Tiles} :
    x ∈ cyl a X v b ↔ x ∈ interval a X ∧ Reads (withEnd v b) x := mem_fiber

lemma terminal_info {v : Tiles} {t : ℕ} (hv : v ∈ terminalLists t) :
    Valid v ∧ duration v < t ∧ LinearPositive v t := by
  obtain ⟨h,hd,hp⟩ := (mem_terminalLists _ _).mp hv
  exact ⟨fun b hb => (h b hb).1,hd,hp⟩

lemma mem_terminalCyl {a X x t : ℕ} {v : Tiles} (hv : v ∈ terminalLists t) :
    x ∈ terminalCyl a X t v ↔ x ∈ interval a X ∧ Terminal t v x := by
  obtain ⟨h₁,h₂,_⟩ := terminal_info hv
  rw [terminalCyl,mem_cyl,Terminal, and_iff_right h₁, and_iff_right h₂]

lemma linear_decomp {a t : ℕ} (ha : 0 < a) (ht : 0 < t) (X : ℕ) :
    linearSet a X t = (terminalLists t).biUnion (terminalCyl a X t) := by
  ext x
  rw [linearSet,Finset.mem_filter,Finset.mem_biUnion]
  constructor
  · rintro ⟨hi,hp⟩
    have hx := ha.trans_le (mem_interval.mp hi).1
    obtain ⟨v,hv⟩ := terminal_exists ht hx (linear_odd ht hp)
    have hm : v ∈ terminalLists t := by
      apply (mem_terminalLists _ _).mpr
      refine ⟨?_,hv.2.1,(terminal_positive hx hv).mp hp⟩
      intro b hb
      have h := hv.2.1
      unfold duration at h
      exact ⟨hv.1 b hb,by have := valid_bound hv.1 b hb; omega⟩
    exact ⟨v,hm,(mem_terminalCyl hm).mpr ⟨hi,hv⟩⟩
  · rintro ⟨v,hv,he⟩
    obtain ⟨hi,hr⟩ := (mem_terminalCyl hv).mp he
    have hx := ha.trans_le (mem_interval.mp hi).1
    exact ⟨hi,(terminal_positive hx hr).mpr (terminal_info hv).2.2⟩

lemma linear_weight_sum {a t : ℕ} (ha : 0 < a) (ht : 0 < t) (X m : ℕ) (u : ℝ) :
    linearWeight a X t m u = ∑ v ∈ terminalLists t, cylWeight a X t m u v := by
  have hd : Set.PairwiseDisjoint (↑(terminalLists t) : Set Tiles) (terminalCyl a X t) := by
    intro v hv w hw hne
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨hi,hr⟩ := (mem_terminalCyl hv).mp h₁
    exact hne (terminal_unique (ha.trans_le (mem_interval.mp hi).1) hr
      ((mem_terminalCyl hw).mp h₂).2)
  rw [linearWeight, linear_decomp ha ht,Finset.sum_biUnion hd] <;> rfl

lemma cylinder_rounding (a X : ℕ) {v : Tiles} (hv : Valid v) {b : ℕ} (hb : 0 < b) :
    |((cyl a X v b).card:ℝ) - (X:ℝ)*fair v.sum*fair b| ≤ 1 := by
  have hn : (withEnd v b).length = v.sum+b := by
    rw [withEnd,List.length_append,(valid_stats hv).1,needle_len hb]
  have hh := fiber_discrepancy a X _ (w:=withEnd v b) rfl
  change |((cyl a X v b).card:ℝ) - (X:ℝ)/(2:ℝ)^(withEnd v b).length| ≤ 1 at hh
  rw [hn,pow_add] at hh
  have he : (X:ℝ)*fair v.sum*fair b = (X:ℝ)/((2:ℝ)^v.sum*2^b) := by
    unfold fair
    rw [div_pow,div_pow,one_pow,one_pow]
    ring
  rw [he]
  exact hh

lemma long_subset {a t b : ℕ} (ha : 0 < a) (X : ℕ) {v : Tiles}
    (hv : v ∈ terminalLists t) (hb : lastBits t v ≤ b) :
    cyl a X v b ⊆ terminalCyl a X t v := by
  intro x hx
  obtain ⟨hi,hr⟩ := mem_cyl.mp hx
  have hx' := ha.trans_le (mem_interval.mp hi).1
  have hu := (terminal_info hv).1
  obtain ⟨hw,ho,hg⟩ := (reads_end hx' hu ((lastBits_pos _ _).trans_le hb)).mp hr
  exact mem_cyl.mpr ⟨hi,(reads_end hx' hu (lastBits_pos _ _)).mpr ⟨hw,ho,hb.trans hg⟩⟩

/-- If b ≤ m the second cylinder subtracts precisely the final triggers
    at level m+1. No extra factor is charged for the following halvings. -/
lemma cyl_weight_short {a t m : ℕ} (ha : 0 < a) (X : ℕ) {v : Tiles}
    (hv : v ∈ terminalLists t) (hb : lastBits t v ≤ m) (u : ℝ) :
    cylWeight a X t m u v = prefixWeight m u v *
      (((terminalCyl a X t v).card:ℝ) - (1-u)*(cyl a X v (m+1)).card) := by
  let E := terminalCyl a X t v
  let F := cyl a X v (m+1)
  have hsub : F ⊆ E := long_subset ha X hv (by omega)
  have hf : (∑ x ∈ E, if x ∈ F then (1:ℝ) else 0) = (F.card:ℝ) := by
    rw [Finset.sum_boole]
    have he : E.filter (fun x => x ∈ F) = F := by
      ext x
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hsub h,h⟩⟩
    rw [he]
  calc
    _ = ∑ x ∈ E, prefixWeight m u v * (1-(1-u)*(if x ∈ F then 1 else (0:ℝ))) := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      obtain ⟨hi,hr⟩ := (mem_terminalCyl hv).mp hx
      have hx' := ha.trans_le (mem_interval.mp hi).1
      have hlong : x ∈ F ↔ m < gap (lastOdd v x) := by
        rw [show F = cyl a X v (m+1) by rfl,mem_cyl,and_iff_right hi]
        exact terminal_long hx' hr hb
      rw [terminal_weight hx' hr,tileWeight]
      by_cases h : m < gap (lastOdd v x)
      · rw [if_neg (not_le.mpr h),if_pos (hlong.mpr h)]
        ring
      · rw [if_pos (le_of_not_gt h),if_neg (mt hlong.mp h)]
        ring
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_sub_distrib, ← Finset.mul_sum,hf,
        Finset.sum_const,nsmul_eq_mul,mul_one]
      <;> rfl

lemma cyl_weight_long {a t m : ℕ} (ha : 0 < a) (X : ℕ) {v : Tiles}
    (hv : v ∈ terminalLists t) (hb : m < lastBits t v) (u : ℝ) :
    cylWeight a X t m u v =
      prefixWeight m u v * u * ((terminalCyl a X t v).card:ℝ) := by
  calc
    _ = ∑ _x ∈ terminalCyl a X t v, prefixWeight m u v * u := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      obtain ⟨hi,hr⟩ := (mem_terminalCyl hv).mp hx
      have hx' := ha.trans_le (mem_interval.mp hi).1
      have hh := hb.trans_le (terminal_end_gap hx' hr).2.2
      rw [terminal_weight hx' hr,tileWeight,if_neg (not_le.mpr hh)]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

/-! ## The two-cylinder error before the first-failure correction -/

lemma fair_cancel (n b : ℕ) : (2:ℝ)^(n+b) * (fair n * fair b) = 1 := by
  rw [fair,fair, ← pow_add, ← mul_pow]
  norm_num

lemma endMass_nonneg {m : ℕ} {u : ℝ} (ha : Admissible m u) (d : ℕ) :
    0 ≤ endMass m d u := by
  by_cases h : terminalBits d ≤ m
  · exact (div_nonneg (fair_pos _).le (by norm_num)).trans (endMass_bounds ha.2.1 ha.2.2 h).1
  · simp only [endMass,if_neg h]
    exact mul_nonneg ha.2.1 (fair_pos _).le

lemma refTerm_nonneg {m : ℕ} {u : ℝ} (ha : Admissible m u) (t : ℕ) (v : Tiles) :
    0 ≤ refTerm m t u v :=
  mul_nonneg (mul_nonneg (fair_pos _).le (prefixWeight_bounds ha v).1) (endMass_nonneg ha _)

lemma two_error {A₁ A₂ u : ℝ} (h₁ : |A₁| ≤ 1) (h₂ : |A₂| ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) : |A₁-(1-u)*A₂| ≤ 2 := by
  have h₃ : |(1-u)*A₂| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu')]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hu)).trans h₂
  obtain ⟨ha,hb⟩ := abs_le.mp h₁
  obtain ⟨hc,hd⟩ := abs_le.mp h₃
  apply abs_le.mpr
  constructor <;> linarith

lemma term_rounding {m t a : ℕ} {u : ℝ} (ha : 0 < a) (hmu : Admissible m u)
    (X : ℕ) {v : Tiles} (hv : v ∈ terminalLists t) :
    |cylWeight a X t m u v - X*refTerm m t u v| ≤
      4*(2:ℝ)^(v.sum+lastBits t v) * refTerm m t u v := by
  let b := lastBits t v
  let P := prefixWeight m u v
  let n := v.sum
  let U := (2:ℝ)^(n+b)
  let A := ((terminalCyl a X t v).card:ℝ) - (X:ℝ)*fair n*fair b
  let H := endMass m (t-duration v) u
  have hU : 0 < U := by unfold U; positivity
  have hP : 0 ≤ P := (prefixWeight_bounds hmu v).1
  have hw : U * (fair n * fair b) = 1 := fair_cancel _ _
  have hval := (terminal_info hv).1
  have hA : |A| ≤ 1 := cylinder_rounding a X hval (lastBits_pos _ _)
  have href : refTerm m t u v = fair n*P*H := rfl
  by_cases h : b ≤ m
  · let A' := ((cyl a X v (m+1)).card:ℝ) - (X:ℝ)*fair n*fair (m+1)
    have hA' : |A'| ≤ 1 := cylinder_rounding a X hval (Nat.succ_pos _)
    have hH : H = fair b - (1-u)*fair (m+1) := if_pos h
    have h₀ : cylWeight a X t m u v-X*refTerm m t u v = P*(A-(1-u)*A') := by
      rw [cyl_weight_short ha X hv h,href,hH]
      dsimp only [P,A,A']
      ring
    have hh : fair b/2 ≤ H := (endMass_bounds hmu.2.1 hmu.2.2
      (d:=t-duration v) h).1
    have h₁ : 1/2 ≤ U*(fair n*H) := by
      have h₂ := mul_le_mul_of_nonneg_left hh (mul_pos hU (fair_pos n)).le
      linarith
    rw [h₀,abs_mul,abs_of_nonneg hP,href]
    change P*|A-(1-u)*A'| ≤ 4*U*(fair n*P*H)
    exact (mul_le_mul_of_nonneg_left (two_error hA hA' hmu.2.1 hmu.2.2) hP).trans
      (by linarith [mul_le_mul_of_nonneg_left h₁ hP])
  · have hH : H = u*fair b := if_neg h
    have h₀ : cylWeight a X t m u v-X*refTerm m t u v = P*u*A := by
      rw [cyl_weight_long ha X hv (lt_of_not_ge h),href,hH]
      dsimp only [P,A]
      ring
    have hpu := mul_nonneg hP hmu.2.1
    rw [h₀,abs_mul,abs_of_nonneg hpu,href,hH]
    change P*u*|A| ≤ 4*U*(fair n*P*(u*fair b))
    calc
      _ ≤ P*u := mul_le_of_le_one_right hpu hA
      _ ≤ 4*(P*u) := by linarith
      _ = 4*(P*u)*(U*(fair n*fair b)) := by rw [hw,mul_one]
      _ = _ := by ring

theorem linear_count_bound {m t a : ℕ} {u : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hmu : Admissible m u) (X : ℕ) :
    |linearWeight a X t m u - (X:ℝ)*positiveRef m t u| ≤
      16 * two (aStar*t)*positiveRef m t u := by
  have href : positiveRef m t u = ∑ v ∈ terminalLists t, refTerm m t u v := rfl
  rw [linear_weight_sum ha ht,href,Finset.mul_sum,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum ?_
  intro v hv
  have h₀ : ((v.sum + lastBits t v : ℕ):ℝ) ≤ aStar*t+2 := by
    rw [Nat.cast_add]
    exact terminal_budget hv
  have h₁ := two_mono h₀
  have htwo : two 2 = 4 := by have hh := two_nat 2; norm_num at hh; exact hh
  rw [two_nat,two_add,htwo] at h₁
  exact (term_rounding ha hmu X hv).trans
    (mul_le_mul_of_nonneg_right (by linarith) (refTerm_nonneg hmu _ _))

end Hailstone
end

/-! # 16 · CriticalBounds.lean -/

/-!
# Theorem 18, part III: uniform numerical bounds and the endpoint sum
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.
We only need weaker versions of (48), with explicit rational constants.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

lemma root_below_four {m : ℕ} {u : ℝ} (ha : Admissible m u) (hm : 4 ≤ m) :
    rootZ m u < 0.45 := by
  have hq : q < 0.45 := by
    linarith [mul_le_mul_of_nonneg_left theta_fine.2.le p_pos.le,ptheta,pq]
  have hb := balance_positive ha hq (by norm_num)
    (cap_four.trans_le (cap_lower (by decide) hm (by norm_num)))
  obtain ⟨_,hu,he⟩ := critical_spec ha
  by_contra! hn
  rcases hn.eq_or_lt with h|h
  · rw [← h] at he; linarith
  · linarith [balance_increasing ha (by norm_num) hu h]

lemma critical_partition_eq {m : ℕ} {u : ℝ} (ha : Admissible m u) :
    let z := rootZ m u
    partitionZ m u z * (1+((m:ℝ)-theta)*(1-z)) = (m:ℝ)*z := by
  let z := rootZ m u
  let S := 1-(1-u)*z^m
  have hz : z < 1 := (critical_spec ha).2.1
  have hp : 0 < 1-z := by linarith
  have h₀ : balance m u z = 0 := (critical_spec ha).2.2
  rw [balance_closed hz] at h₀
  have h₁ := (mul_eq_zero.mp h₀).resolve_left (one_div_ne_zero hp.ne')
  have h₂ : 1/(1-z)*S + ((m:ℝ)-theta)*S = m := by
    dsimp only [S]
    linarith
  have he : partitionZ m u z * (1+((m:ℝ)-theta)*(1-z)) =
      z*(1/(1-z)*S + ((m:ℝ)-theta)*S) := by
    unfold partitionZ S
    field_simp <;> ring
  change partitionZ m u z * (1+((m:ℝ)-theta)*(1-z)) = (m:ℝ)*z
  rw [he,h₂,mul_comm]

lemma Z_closed {z : ℝ} (hz : z < 1) (m : ℕ) :
    Z m z = z/(1-z)*(1-z^m) := by
  have hp : 0 < 1-z := by linarith
  induction m with
  | zero => simp [Z]
  | succ m ih =>
    have h : Z (m+1) z = Z m z + z^(m+1) := Finset.sum_range_succ _ _
    rw [h,ih,pow_succ]
    field_simp <;> ring

lemma Z_mono {m n : ℕ} (h : m ≤ n) {z : ℝ} (hz : 0 < z) : Z m z ≤ Z n z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => (pow_pos hz _).le)

lemma Z_le_partition {m : ℕ} {u z : ℝ} (ha : Admissible m u) (hz : 0 < z) (hu : z < 1) :
    Z m z ≤ partitionZ m u z := by
  rw [Z_closed hu,partitionZ]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_of_le_one_left (pow_pos hz _).le (sub_le_self _ ha.2.1)) _)
      (div_pos hz (sub_pos.mpr hu)).le

lemma partition_bounds {m : ℕ} {u : ℝ} (ha : Admissible m u) :
    let z := rootZ m u
    13/27 ≤ partitionZ m u z ∧ 2*z*partitionZ m u z < 1 := by
  let z := rootZ m u
  let P := partitionZ m u z
  have hz : 0 < z := (critical_spec ha).1
  have hu : z < 1 := (critical_spec ha).2.1
  have h₀ : 1/3 ≤ z := q_lower.le.trans (critical_bounds ha).1
  have h₁ : z < 0.513 := (critical_bounds ha).2
  have hp : 0 < P := criticalZ_pos ha
  change 13/27 ≤ P ∧ 2*z*P < 1
  constructor
  · calc
      _ = Z 3 (1/3) := by norm_num [Z,Finset.sum_range_succ]
      _ ≤ Z 3 z := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by norm_num) h₀ _
      _ ≤ Z m z := Z_mono ha.1 hz
      _ ≤ _ := Z_le_partition ha hz hu
  · by_cases hm : m=3
    · have he : P * (1+((m:ℝ)-theta)*(1-z)) = (m:ℝ)*z := critical_partition_eq ha
      have he₃ : (m:ℝ)=3 := by exact_mod_cast hm
      rw [he₃] at he
      have htmp : 1.68 ≤ 1+(3-theta)*(1-z) := by
        have h := mul_le_mul (show (1.415:ℝ) ≤ 3-theta by linarith [theta_fine.2])
          (show (0.487:ℝ) ≤ 1-z by linarith) (by norm_num) (by linarith [theta_fine.2])
        linarith
      have hP : P < 0.92 := by linarith [mul_le_mul_of_nonneg_left htmp hp.le]
      linarith [mul_le_mul h₁.le hP.le hp.le (by norm_num)]
    · have he : z < 0.45 := root_below_four ha (by have := ha.1;omega)
      have hle : P ≤ z/(1-z) :=
        mul_le_of_le_one_right (div_pos hz (sub_pos.mpr hu)).le
          (sub_le_self _ (cap_penalty ha).1)
      have hp' : P ≤ 1 := hle.trans ((div_le_one (by linarith)).mpr (by linarith))
      linarith [mul_le_of_le_one_right hz.le hp']

lemma kappa_bounds {m : ℕ} {u : ℝ} (ha : Admissible m u) :
    0 < kappa m u ∧ kappa m u ≤ Real.log 8 := by
  let z := rootZ m u
  let P := partitionZ m u z
  have hz : 1/3 ≤ z := q_lower.le.trans (critical_bounds ha).1
  have hZ : 13/27 ≤ P := (partition_bounds ha).1
  have h₀ : 0 < 2*z*P := by
    have hz' : 0 < z := (critical_spec ha).1
    have hp : 0 < P := criticalZ_pos ha
    positivity
  have h₁ : 1/8 ≤ 2*z*P := by
    linarith [mul_le_mul hz hZ (by norm_num) (by linarith)]
  have h₂ := Real.log_le_log (by norm_num : (0:ℝ)<1/8) h₁
  rw [Real.log_div one_ne_zero (by norm_num),Real.log_one] at h₂
  have hn := Real.log_neg h₀ (show 2*z*P < 1 from (partition_bounds ha).2)
  change 0 < -Real.log (2*z*P)/(1+theta) ∧ -Real.log (2*z*P)/(1+theta) ≤ Real.log 8
  exact ⟨div_pos (by linarith) (by linarith [theta_pos]),
    (div_le_self (by linarith) (by linarith [theta_pos])).trans (by linarith)⟩

lemma weak_R_lower {m : ℕ} {u : ℝ} (ha : Admissible m u) : 0.7 < criticalR m u := by
  let z := rootZ m u
  let P := partitionZ m u z
  have hz : 0 < z := (critical_spec ha).1
  have hu : z < 0.513 := (critical_bounds ha).2
  have hp : 13/27 ≤ P := (partition_bounds ha).1
  have h₀ := Real.log_le_log (by norm_num : (0:ℝ) < 13/27) hp
  have h₁ := Real.log_le_log (show 0 < 2*z by positivity)
    (show 2*z ≤ 1.026 by linarith)
  have h₂ : theta * Real.log (2*z) ≤ 2*Real.log 1.026 :=
    (mul_le_mul_of_nonneg_left h₁ theta_pos.le).trans (mul_le_mul_of_nonneg_right
      theta_bounds.2.le (Real.log_pos (by norm_num : (1:ℝ)<1.026)).le)
  have h₃ := Real.log_lt_log (by norm_num : (0:ℝ) < 0.7^5 * 1.026^4)
    (show (0.7:ℝ)^5*1.026^4 < (13/27:ℝ)^2 by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow,Real.log_pow] at h₃
  push_cast at h₃
  have h₄ := mul_le_mul_of_nonpos_right theta_bounds.1.le
    (Real.log_neg (by norm_num : (0:ℝ) < 0.7) (by norm_num)).le
  change 0.7 < Real.exp ((Real.log P - theta*Real.log (2*z))/(1+theta))
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 0.7)).mp
  exact (lt_div_iff₀ (by linarith [theta_pos] : 0 < 1+theta)).mpr (by linarith)

def directBase (m : ℕ) (u : ℝ) := two aStar * criticalR m u

lemma aStar_lower : 0.6 ≤ aStar := by
  exact (le_div_iff₀ (by linarith [theta_pos] : 0 < 1+theta)).mpr
    (by linarith [theta_bounds.1])

lemma direct_base_lower {m : ℕ} {u : ℝ} (ha : Admissible m u) :
    1.05 ≤ directBase m u := by
  have h : 1.5 ≤ two aStar := by
    refine le_trans ?_ (two_mono aStar_lower)
    refine (lt_of_pow_lt_pow_left₀ 5 (two_pos _).le ?_).le
    rw [← two_mul_nat,show (↑(5:ℕ):ℝ)*0.6 = ↑(3:ℕ) by norm_num,two_nat]
    norm_num
  unfold directBase
  linarith [mul_le_mul h (weak_R_lower ha).le (by norm_num) (two_pos _).le]

lemma directBase_pow (m t : ℕ) (u : ℝ) :
    directBase m u^t = two (aStar*t)*criticalR m u^t := by
  rw [directBase,mul_pow,← two_mul_nat,mul_comm (t:ℝ)]

/-! ## At any fixed duration the total tilted path mass is at most one -/

lemma critProb_nonneg {m : ℕ} {u : ℝ} (ha : Admissible m u) (a : ℕ) :
    0 ≤ critProb m u a := by
  have hw : 0 ≤ tileWeight m u a := by
    unfold tileWeight
    split
    · exact zero_le_one
    · exact ha.2.1
  exact div_nonneg (mul_nonneg hw (pow_pos (critical_spec ha).1 _).le) (criticalZ_pos ha).le

lemma critPath_cons (m : ℕ) (u : ℝ) (a : ℕ) (v : Tiles) :
    critPath m u (a::v) = critProb m u a * critPath m u v := by simp [critPath]

lemma critPath_nonneg {m : ℕ} {u : ℝ} (ha : Admissible m u) (v : Tiles) :
    0 ≤ critPath m u v := by
  induction v with
  | nil => simp [critPath]
  | cons a v ih =>
    rw [critPath_cons]
    exact mul_nonneg (critProb_nonneg ha a) ih

lemma partial_Z {z : ℝ} (hz : z < 1) (m n : ℕ) (u : ℝ) (hn : m ≤ n) :
    (∑ i ∈ Finset.range n, tileWeight m u (i+1) * z^(i+1)) =
      partitionZ m u z - u*z^(n+1)/(1-z) := by
  have hp : 0 < 1-z := sub_pos.mpr hz
  induction n, hn using Nat.le_induction with
  | base =>
    have hs : (∑ i ∈ Finset.range m, tileWeight m u (i+1) * z^(i+1)) = Z m z := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hh := Finset.mem_range.mp hi
      rw [tileWeight,if_pos (by omega),one_mul]
    rw [hs,Z_closed hz,partitionZ,pow_succ]
    field_simp <;> ring
  | succ n h ih =>
    rw [Finset.sum_range_succ,ih,tileWeight,if_neg (by omega : ¬ n+1 ≤ m),
      pow_succ z (n+1)]
    field_simp <;> ring

lemma critProb_partial {m : ℕ} {u : ℝ} (ha : Admissible m u) (n : ℕ) :
    (∑ i ∈ Finset.range n, critProb m u (i+1)) ≤ 1 := by
  let z := rootZ m u
  have hz : 0 < z := (critical_spec ha).1
  have hu : z < 1 := (critical_spec ha).2.1
  simp only [critProb, ← Finset.sum_div]
  apply (div_le_one (criticalZ_pos ha)).mpr
  rcases le_total n m with h|h
  · have he : (∑ i ∈ Finset.range n, tileWeight m u (i+1)*z^(i+1)) = Z n z := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hh := Finset.mem_range.mp hi
      rw [tileWeight,if_pos (by omega),one_mul]
    exact he.le.trans ((Z_mono h hz).trans (Z_le_partition ha hz hu))
  · exact (partial_Z hu m n u h).le.trans (sub_le_self _
      (div_nonneg (mul_nonneg ha.2.1 (pow_pos hz _).le) (sub_pos.mpr hu).le))

lemma stopped_critPath {m : ℕ} {u : ℝ} (ha : Admissible m u) (N r : ℕ) :
    (∑ v ∈ paths N r, critPath m u v) ≤ 1 := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr : r = 0
    · simp [hr,critPath]
    rw [sum_paths N (Nat.pos_of_ne_zero hr)]
    refine le_trans ?_ (critProb_partial ha N)
    refine Finset.sum_le_sum ?_
    intro i _
    simp only [critPath_cons,← Finset.mul_sum]
    exact mul_le_of_le_one_right (critProb_nonneg ha _) (ih (r-(i+2)) (by omega))

def compositions (j : ℕ) := (paths j j).filter (fun v => duration v = j)

lemma valid_path {v : Tiles} (hv : Valid v) (N : ℕ) (hn : duration v ≤ N) :
    v ∈ paths N (duration v) := by
  induction v with
  | nil => simp
  | cons a v ih =>
    obtain ⟨ha,hv⟩ := (valid_cons _ _).mp hv
    rw [duration_cons] at hn ⊢
    refine path_cons_iff.mpr ⟨by omega,ha,by omega,?_⟩
    rw [Nat.add_sub_cancel_left]
    exact ih hv (by omega)

lemma mem_compositions {v : Tiles} {j : ℕ} (hv : Valid v) (hj : duration v = j) :
    v ∈ compositions j := by
  subst j
  exact Finset.mem_filter.mpr ⟨valid_path hv _ le_rfl,rfl⟩

lemma composition_mass {m : ℕ} {u : ℝ} (ha : Admissible m u) (j : ℕ) :
    (∑ v ∈ compositions j, critPath m u v) ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun v _ _ => critPath_nonneg ha v)).trans (stopped_critPath ha j j)

lemma terminal_slice_mass {m : ℕ} {u : ℝ} (ha : Admissible m u) (t j : ℕ) :
    (∑ v ∈ terminalLists t with duration v = j, critPath m u v) ≤ 1 := by
  refine le_trans ?_ (composition_mass ha j)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => critPath_nonneg ha v)
  intro v hv
  obtain ⟨hv,he⟩ := Finset.mem_filter.mp hv
  exact mem_compositions (terminal_info hv).1 he

lemma endMass_upper {m : ℕ} {u : ℝ} (ha : Admissible m u) (d : ℕ) :
    endMass m d u ≤ 2*fair d := by
  have h₀ : endMass m d u ≤ fair (terminalBits d) := by
    rw [endMass_formula]
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr ha.2.2) (fair_pos _).le)
  have h₁ : fair (terminalBits d + 1) ≤ fair d :=
    pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (by unfold terminalBits;omega)
  rw [fair_succ] at h₁
  linarith

lemma terminal_decay {m : ℕ} {u : ℝ} (ha : Admissible m u) (d : ℕ) :
    endMass m d u / criticalR m u ^ d ≤ 2*(3/4:ℝ)^d := by
  have hr := criticalR_pos m u
  have he : (1/2:ℝ)/criticalR m u ≤ 3/4 :=
    (div_le_iff₀ hr).mpr (by linarith [weak_R_lower ha])
  calc
    _ ≤ (2*fair d)/criticalR m u^d :=
      div_le_div_of_nonneg_right (endMass_upper ha d) (pow_pos hr _).le
    _ = 2*((1/2:ℝ)/criticalR m u)^d := by rw [fair,div_pow (1/2:ℝ) (criticalR m u) d,mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he d) (by norm_num)

lemma terminal_height {t : ℕ} {v : Tiles} (hv : v ∈ terminalLists t) :
    0 ≤ tileHeight v := by
  have hp := (terminal_info hv).2.2
  cases v with
  | nil => simp [tileHeight]
  | cons a v =>
    have h := hp.1 (a::v).length (by simp) le_rfl
    rw [List.take_length] at h
    exact h.le

lemma sum_end_decay (t : ℕ) :
    (∑ j ∈ Finset.range t, 2*(3/4:ℝ)^(t-j)) ≤ 8 := by
  have h := geom_sum_mul (3/4:ℝ) t
  have hl : (∑ j ∈ Finset.range t, (3/4:ℝ)^j) ≤ 4 := by
    linarith [show (0:ℝ) ≤ (3/4:ℝ)^t by positivity]
  rw [← Finset.mul_sum]
  have he := Finset.sum_range_reflect (fun j => (3/4:ℝ)^j) t
  have hu : (∑ j ∈ Finset.range t, (3/4:ℝ)^(t-j)) ≤
      ∑ j ∈ Finset.range t, (3/4:ℝ)^(t-1-j) :=
    Finset.sum_le_sum fun _ _ => pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

theorem positiveRef_upper {m : ℕ} {u : ℝ} (ha : Admissible m u) (t : ℕ) :
    positiveRef m t u ≤ 8*criticalR m u^t := by
  have hr := criticalR_pos m u
  rw [← div_le_iff₀ (pow_pos hr t),paper_eq_fifty_one ha]
  have hmap : ∀ v ∈ terminalLists t, duration v ∈ Finset.range t :=
    fun v hv => Finset.mem_range.mpr (terminal_info hv).2.1
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine le_trans ?_ (sum_end_decay t)
  refine Finset.sum_le_sum ?_
  intro j _
  let B₀ := 2*(3/4:ℝ)^(t-j)
  have hB : 0 ≤ B₀ := by unfold B₀; positivity
  calc
    _ ≤ ∑ v ∈ terminalLists t with duration v = j, B₀ * critPath m u v := by
      refine Finset.sum_le_sum ?_
      intro v hv
      obtain ⟨hv,hj⟩ := Finset.mem_filter.mp hv
      rw [hj]
      have he : Real.exp (-kappa m u * tileHeight v) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (kappa_bounds ha).1.le) (terminal_height hv))
      have hp : 0 ≤ endMass m (t-j) u / criticalR m u^(t-j) :=
        div_nonneg (endMass_nonneg ha _) (pow_pos hr _).le
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hp he).trans
        (terminal_decay ha _)) (critPath_nonneg ha v)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right hB (terminal_slice_mass ha t j)

end Hailstone
end

/-! # 17 · FirstNegative.lean -/

/-!
# Theorem 18, part IV: first failure of the linear test, equation (57)
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

def FirstNegative (j x : ℕ) : Prop :=
  0 < j ∧ gain j x < 0 ∧ ∀ i < j, 0 ≤ gain i x

lemma gain_nonzero {j : ℕ} (hj : 0 < j) (x : ℕ) : gain j x ≠ 0 := by
  intro h
  let K := ordinaryOnes j x
  have hK : K ≤ j := by
    have h' : 2*K ≤ j+1 := ordinary_separation j x
    omega
  change (1+theta)*(K:ℝ)-(j:ℝ) = 0 at h
  let n := j-K
  have hn : (n:ℝ) = (j:ℝ)-K := Nat.cast_sub hK
  have hlog : Real.log ((2:ℝ)^n) = Real.log ((3:ℝ)^K) := by
    rw [Real.log_pow,Real.log_pow]
    have h₁ := congrArg (fun z : ℝ => z * Real.log 2) hn
    have h₂ := congrArg (fun z : ℝ => z * Real.log 2) h
    have h₃ := congrArg (fun z : ℝ => (K:ℝ)*z) theta_log
    linarith
  have he : (2:ℝ)^n = (3:ℝ)^K :=
    Real.log_injOn_pos (show 0 < (2:ℝ)^n by positivity)
      (show 0 < (3:ℝ)^K by positivity) hlog
  have he' : (2:ℕ)^n = 3^K := by exact_mod_cast he
  have hc : Nat.Coprime (2^n) (3^K) := (show Nat.Coprime 2 3 by decide).pow _ _
  have h2 := hc.eq_one_of_dvd (by rw [he'] <;> exact dvd_refl _)
  have h3 : (3:ℕ)^K = 1 := he'.symm.trans h2
  have hn0 : n = 0 := by
    by_contra! hn0
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ n by omega)
    omega
  have hk0 : K = 0 := by
    by_contra! hk0
    have := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show 1 ≤ K by omega)
    omega
  unfold n at hn0
  omega

lemma first_negative_exists {x t : ℕ} (hn : ¬ Advances 0 t x) :
    ∃ j ≤ t, FirstNegative j x := by
  let E := (Finset.range (t+1)).filter fun i => 0 < i ∧ gain i x ≤ 0
  have he : E.Nonempty := by
    unfold Advances at hn
    push_neg at hn
    obtain ⟨j,hj,hu,hg⟩ := hn
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hj,by linarith⟩⟩
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image E id he
  obtain ⟨hr,hp,hg⟩ := Finset.mem_filter.mp hj
  have hu := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  refine ⟨j,hu,hp,lt_of_le_of_ne hg (gain_nonzero hp x),?_⟩
  intro i hi
  by_cases h : i=0
  · simp [h,gain]
  by_contra! hneg
  have hm : i ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,hneg.le⟩
  exact (not_lt_of_ge (show j ≤ i from hmin i hm)) hi

lemma first_negative_height {x j : ℕ} (hb : bit x = true) (hh : FirstNegative j x) :
    -1 < gain j x := by
  obtain ⟨hp,hn,hprev⟩ := hh
  cases j with
  | zero => omega
  | succ i =>
    by_cases he : i=0
    · subst i
      have h₁ : ordinaryOnes 1 x = 1 := by simp [ordinaryOnes,hb]
      rw [gain,h₁]
      push_cast
      linarith [theta_pos]
    have h₀ : 0 < gain i x :=
      lt_of_le_of_ne (hprev i (by omega)) (Ne.symm (gain_nonzero (by omega) x))
    have heq := gain_add i 1 x
    have hl : -1 ≤ gain 1 (C^[i] x) := by
      rw [gain,Nat.cast_one]
      have hθ := theta_pos
      linarith [mul_nonneg (show 0 ≤ 1+theta by linarith)
        (Nat.cast_nonneg (ordinaryOnes 1 (C^[i] x)) : 0 ≤ (ordinaryOnes 1 (C^[i] x):ℝ))]
    linarith

theorem paper_eq_fifty_seven {j x : ℕ} (hb : bit x = true) (h : FirstNegative j x) :
    -1 < gain j x ∧ gain j x < 0 ∧
    ordinaryOnes j x = ⌊(j:ℝ)/(1+theta)⌋₊ ∧
    j - ordinaryOnes j x = ⌈aStar*j⌉₊ := by
  have hh := first_negative_height hb h
  have hz := h.2.1
  have hp := h.1
  have hden : 0 < 1+theta := by linarith [theta_pos]
  let K := ordinaryOnes j x
  have hK : K ≤ j := by
    have h' : 2*K ≤ j+1 := ordinary_separation j x
    omega
  have hl : (K:ℝ) < (j:ℝ)/(1+theta) := by
    rw [lt_div_iff₀ hden]
    change (1+theta)*(K:ℝ)-(j:ℝ) < 0 at hz
    linarith
  have hu : (j:ℝ)/(1+theta) < (K:ℝ)+1 := by
    rw [div_lt_iff₀ hden]
    change -1 < (1+theta)*(K:ℝ)-(j:ℝ) at hh
    linarith [theta_pos]
  have he : aStar*(j:ℝ) = j - (j:ℝ)/(1+theta) := by
    unfold aStar
    field_simp <;> ring
  refine ⟨hh,hz,?_,?_⟩
  · change K = _
    apply le_antisymm (Nat.le_floor hl.le)
    have h' := Nat.floor_le (show 0 ≤ (j:ℝ)/(1+theta) by positivity)
    have h₀ : (⌊(j:ℝ)/(1+theta)⌋₊:ℝ) < ((K+1:ℕ):ℝ) := by
      rw [Nat.cast_succ]; linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast h₀)
  · change j-K = _
    apply le_antisymm
    · have hpos := aStar_lower
      have hc := Nat.le_ceil (aStar*(j:ℝ))
      have h₀ : ((j-K:ℕ):ℝ) < ((⌈aStar*(j:ℝ)⌉₊+1:ℕ):ℝ) := by
        rw [Nat.cast_sub hK,Nat.cast_succ]
        linarith
      exact Nat.le_of_lt_succ (by exact_mod_cast h₀)
    · apply Nat.ceil_le.mpr
      rw [Nat.cast_sub hK]
      linarith

lemma first_negative_last {j x : ℕ} {v : Tiles} (hx : 0 < x) (ht : Terminal j v x)
    (hh : FirstNegative j x) : duration v + 2 ≤ j := by
  have hd := ht.2.1
  by_contra! he
  have hj : j = duration v + 1 := by omega
  have h₁ := hh.2.2 _ hd
  have h₂ := hh.2.1
  rw [hj,gain_add] at h₂
  have hb := (terminal_end_gap hx ht).2.1
  have h₃ : gain 1 (C^[duration v] x) = theta := by
    have ho : ordinaryOnes 1 (C^[duration v] x) = 1 := by
      change ordinaryOnes 1 (lastOdd v x) = 1
      simp [ordinaryOnes,hb]
    rw [gain,ho,Nat.cast_one]
    ring
  linarith [theta_pos]

/-! ## The arithmetic gap controls the size of an extra start -/

lemma tile_gain {v : Tiles} {x : ℕ} (hv : Valid v) (hw : Reads (tileWord v) x) :
    gain (duration v) x = tileHeight v := by
  have hn := ordinary_bits (tileWord v).length x
  change bits (tileWord v).length x = tileWord v at hw
  rw [hw,tileClock hv,(valid_stats hv).2] at hn
  rw [gain,hn,tileHeight,duration,Nat.cast_add]
  ring

lemma negative_gap {v : Tiles} (hg : tileHeight v < 0) :
    (3:ℕ)^v.length+1 ≤ 2^v.sum := by
  have h : Real.log ((3:ℝ)^v.length) < Real.log ((2:ℝ)^v.sum) := by
    rw [Real.log_pow,Real.log_pow]
    have hh := mul_lt_mul_of_pos_right hg log2_pos
    unfold tileHeight at hh
    have ht := congrArg (fun b : ℝ => b * (v.length:ℝ)) theta_log
    linarith
  have h' := (Real.log_lt_log_iff (by positivity) (by positivity)).mp h
  have hn : (3:ℕ)^v.length < 2^v.sum := by exact_mod_cast h'
  exact hn

/-- Take the log of the product of the odd corrections. The lower
    bound 1/(3^K+1) uses only the integer gap, with no approximation
    theorem about linear forms in logarithms. -/
lemma extra_size {x : ℕ} {v : Tiles} (hx : 0 < x) (hv : Valid v)
    (hw : Reads (tileWord v) x) (hs : NoDrop (duration v) x) (hg : tileHeight v < 0) :
    x ≤ 2^v.sum * duration v := by
  obtain ⟨hl,ho⟩ := valid_stats hv
  have hb : bits v.sum x = tileWord v := by
    change bits (tileWord v).length x = tileWord v at hw
    rw [hl] at hw
    exact hw
  have he : cost (bits v.sum x) = duration v := by rw [hb,tileClock hv]
  have hi := (clock_inputs x (duration v) v.sum (by omega) hs).1
  have hlog := log_steps v.sum x x hx hi
  rw [hb,ho] at hlog
  have hy : x ≤ T^[v.sum] x := by rw [← cost_clock,he]; exact hs _ le_rfl
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have hxy : (x:ℝ) ≤ ((T^[v.sum] x:ℕ):ℝ) := by exact_mod_cast hy
  have h₀ := Real.log_le_log hx' hxy
  let P := (3:ℝ)^v.length
  let Q := (2:ℝ)^v.sum
  have hp : 0 < P := by unfold P; positivity
  have hq : 0 < Q := by unfold Q; positivity
  have hgap : P+1 ≤ Q := by
    dsimp only [P,Q]
    exact_mod_cast negative_gap hg
  have h₁ := Real.log_le_log (show 0 < P+1 by positivity) hgap
  have h₂ := log_tangent hp (show 0 < P+1 by positivity)
  have h₃ : 1/(P+1) ≤ Real.log Q - Real.log P := by
    rw [show P-(P+1) = -1 by ring,neg_div] at h₂
    linarith
  have h₄ : 1/(P+1) ≤ (v.sum:ℝ)/(3*(x:ℝ)) := by
    have hlp : Real.log P = (v.length:ℝ)*Real.log 3 := Real.log_pow _ _
    have hlq : Real.log Q = (v.sum:ℝ)*Real.log 2 := Real.log_pow _ _
    rw [← mul_div_assoc, mul_one] at hlog
    linarith
  have h₅ := (div_le_div_iff₀ (by positivity) (by positivity)).mp h₄
  have hn : (v.sum:ℝ) ≤ duration v := by
    exact_mod_cast (show v.sum ≤ duration v by unfold duration;omega)
  have h₆ := mul_le_mul hn hgap (by positivity) (Nat.cast_nonneg _)
  have hu : (x:ℝ) ≤ (2:ℝ)^v.sum * (duration v:ℝ) := by
    change (x:ℝ) ≤ Q * (duration v:ℝ)
    linarith
  exact_mod_cast hu

lemma trunc_valid {v : Tiles} (hv : Valid v) {b : ℕ} (hb : 0 < b) : Valid (v++[b]) := by
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · exact hv a h
  · rw [List.mem_singleton.mp h]
    exact hb

lemma trunc_word (v : Tiles) (b : ℕ) : tileWord (v++[b]) = withEnd v b := by
  simp [tileWord,withEnd,List.flatMap_append]

lemma trunc_duration {v : Tiles} {j : ℕ} (h : duration v + 2 ≤ j) :
    duration (v++[lastBits j v]) = j := by
  unfold lastBits terminalBits
  simp only [duration,List.sum_append,List.sum_cons,List.sum_nil,List.length_append,
    List.length_singleton] at h ⊢
  omega

lemma cluster_monotone {j t : ℕ} (h : j ≤ t) (m x : ℕ) :
    clusters m j x ≤ clusters m t x := by
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.range_mono (by omega))

lemma tileWeight_anti {m b a : ℕ} {u : ℝ} (ha : Admissible m u) (hb : b ≤ a) :
    tileWeight m u a ≤ tileWeight m u b := by
  unfold tileWeight
  split <;> split
  · exact le_rfl
  · omega
  · exact ha.2.2
  · exact le_rfl

/-- Extend the final observed piece by no unseen letters. This
    truncation can only increase its weight when 0 ≤ u ≤ 1. -/
lemma charge_first_negative {t j x m : ℕ} {u : ℝ}
    (ha : Admissible m u) (hx : 0 < x) (hs : NoDrop t x) (hj : j ≤ t)
    (hh : FirstNegative j x) :
    ∃ v ∈ compositions j, -1 < tileHeight v ∧ tileHeight v < 0 ∧
      x ∈ fiber 1 (2^v.sum * j) v.sum (tileWord v) ∧
      u^clusters m t x ≤ prefixWeight m u v := by
  have hs' : NoDrop j x := fun i hi => hs i (hi.trans hj)
  have hb := survivor_odd hh.1 hx hs'
  obtain ⟨w,hw⟩ := terminal_exists hh.1 hx hb
  let b := lastBits j w
  let v := w++[b]
  have hv : Valid v := trunc_valid hw.1 (lastBits_pos _ _)
  have hd : duration v = j := trunc_duration (first_negative_last hx hw hh)
  have hr : Reads (tileWord v) x := by
    rw [show v = w++[b] by rfl,trunc_word]
    exact hw.2.2
  have hg := tile_gain hv hr
  rw [hd] at hg
  have hneg : tileHeight v < 0 := hg.symm.trans_lt hh.2.1
  have hlow : -1 < tileHeight v := (first_negative_height hb hh).trans_eq hg
  refine ⟨v,mem_compositions hv hd,hlow,hneg,?_,?_⟩
  · have hsize := extra_size hx hv hr (by rw [hd];exact hs') hneg
    rw [hd] at hsize
    change bits (tileWord v).length x = tileWord v at hr
    rw [(valid_stats hv).1] at hr
    exact mem_fiber.mpr ⟨mem_interval.mpr ⟨hx,by omega⟩,hr⟩
  · have hgap : b ≤ gap (lastOdd w x) := (terminal_end_gap hx hw).2.2
    have he : prefixWeight m u v = prefixWeight m u w * tileWeight m u b := by
      simp [v,prefixWeight]
    refine (pow_le_pow_of_le_one ha.2.1 ha.2.2 (cluster_monotone hj m x)).trans ?_
    rw [terminal_weight hx hw,he]
    exact mul_le_mul_of_nonneg_left (tileWeight_anti ha hgap) (prefixWeight_bounds ha w).1

end Hailstone
end

/-! # 18 · Direct.lean -/

/-!
# Theorem 18, part V: counting the first failure and adding the errors
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

def redCompositions (j : ℕ) :=
  (compositions j).filter fun v => -1 < tileHeight v ∧ tileHeight v < 0

def candidateStarts (j : ℕ) (v : Tiles) :=
  fiber 1 (2^v.sum*j) v.sum (tileWord v)

def charge (m j : ℕ) (u : ℝ) (x : ℕ) :=
  ∑ v ∈ redCompositions j, if x ∈ candidateStarts j v then prefixWeight m u v else 0

def extraStarts (a X t : ℕ) := survivors a X t \ linearSet a X t

lemma red_time {j : ℕ} {v : Tiles} (hv : v ∈ redCompositions j) : duration v = j :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2

lemma red_length {j : ℕ} {v : Tiles} (hv : v ∈ redCompositions j) :
    (tileWord v).length = v.sum := by
  have hp : v ∈ paths j j := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
  exact (path_stats hp).1

lemma red_budget {j : ℕ} {v : Tiles} (hv : v ∈ redCompositions j) :
    (v.sum:ℝ) ≤ aStar*j+1 := by
  have hh := (Finset.mem_filter.mp hv).2.1
  have hd := red_time hv
  have he : (v.sum:ℝ)+v.length = j := by
    unfold duration at hd
    exact_mod_cast hd
  have hθ : 0 < 1+theta := by linarith [theta_pos]
  have h₀ : (v.sum:ℝ)-1 ≤ theta*(j:ℝ)/(1+theta) := by
    apply (le_div_iff₀ hθ).mpr
    unfold tileHeight at hh
    linarith [congrArg (fun r : ℝ => theta*r) he,theta_pos]
  rw [aStar,div_mul_eq_mul_div]
  linarith

lemma red_weight {m j : ℕ} {u : ℝ} {v : Tiles}
    (ha : Admissible m u) (hv : v ∈ redCompositions j) :
    prefixWeight m u v ≤ 16*directBase m u^j * critPath m u v := by
  have he := (Finset.mem_filter.mp hv).2.1
  obtain ⟨hk,hk'⟩ := kappa_bounds ha
  have hex : Real.exp (-kappa m u*tileHeight v) ≤ 8 := by
    have h : -kappa m u*tileHeight v ≤ Real.log 8 := by
      linarith [mul_le_mul_of_nonneg_left he.le hk.le]
    exact (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log (by norm_num))
  have hpow := two_mono (red_budget hv)
  rw [two_nat,two_add,two_one] at hpow
  have hr := criticalR_pos m u
  have hp := critPath_nonneg ha v
  have hcancel : (2:ℝ)^v.sum * fair v.sum = 1 := by
    rw [fair,← mul_pow]
    norm_num
  calc
    _ = (2:ℝ)^v.sum*(fair v.sum * prefixWeight m u v) := by
      rw [← mul_assoc,hcancel,one_mul]
    _ = (2:ℝ)^v.sum*(criticalR m u^j * Real.exp (-kappa m u*tileHeight v) *
        critPath m u v) := by rw [crit_tilt ha, red_time hv]
    _ ≤ (two (aStar*j)*2)*(criticalR m u^j*8*critPath m u v) :=
      mul_le_mul hpow
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex (pow_pos hr _).le) hp)
        (by positivity) (mul_pos (two_pos _) (by norm_num)).le
    _ = _ := by rw [directBase_pow]; ring

lemma red_total {m : ℕ} {u : ℝ} (ha : Admissible m u) (j : ℕ) :
    (∑ v ∈ redCompositions j, prefixWeight m u v) ≤ 16*directBase m u^j := by
  have hsub : redCompositions j ⊆ compositions j := Finset.filter_subset _ _
  have hc : (∑ v ∈ redCompositions j, critPath m u v) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => critPath_nonneg ha v)).trans
      (composition_mass ha j)
  have hd : 0 < directBase m u := by linarith [direct_base_lower ha]
  calc
    _ ≤ ∑ v ∈ redCompositions j, 16*directBase m u^j * critPath m u v :=
      Finset.sum_le_sum fun _ hv => red_weight ha hv
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (by positivity) hc

lemma candidate_count {j : ℕ} {v : Tiles} (hv : v ∈ redCompositions j) :
    (candidateStarts j v).card = j := fiber_multiple _ _ _ (red_length hv)

lemma single_charge_nonneg {m : ℕ} {u : ℝ} (ha : Admissible m u)
    (j x : ℕ) (v : Tiles) :
    0 ≤ (if x ∈ candidateStarts j v then prefixWeight m u v else 0) := by
  split
  · exact (prefixWeight_bounds ha v).1
  · exact le_rfl

lemma charge_nonneg {m : ℕ} {u : ℝ} (ha : Admissible m u) (j x : ℕ) :
    0 ≤ charge m j u x := Finset.sum_nonneg fun v _ => single_charge_nonneg ha j x v

lemma charge_sum {m : ℕ} {u : ℝ} (ha : Admissible m u) (E : Finset ℕ) (j : ℕ) :
    (∑ x ∈ E, charge m j u x) ≤ (j:ℝ)*(16*directBase m u^j) := by
  unfold charge
  rw [Finset.sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (red_total ha j) (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro v hv
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hsub : E.filter (fun x => x ∈ candidateStarts j v) ⊆ candidateStarts j v :=
    fun _ hx => (Finset.mem_filter.mp hx).2
  refine mul_le_mul_of_nonneg_right ?_ (prefixWeight_bounds ha v).1
  exact_mod_cast (Finset.card_le_card hsub).trans_eq (candidate_count hv)

lemma charge_covers {a X t m x : ℕ} {u : ℝ} (ha : 0 < a) (hmu : Admissible m u)
    (hx : x ∈ extraStarts a X t) :
    u^clusters m t x ≤ ∑ j ∈ Finset.range (t+1), charge m j u x := by
  obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hx
  have hp := surviving_start_pos ha hs
  obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hs
  have hfail : ¬ Advances 0 t x := fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩)
  obtain ⟨j,hj,hneg⟩ := first_negative_exists hfail
  obtain ⟨v,hv,hl,hu,hc,hw⟩ := charge_first_negative hmu hp hd hj hneg
  have hred : v ∈ redCompositions j := Finset.mem_filter.mpr ⟨hv,hl,hu⟩
  have hc' : x ∈ candidateStarts j v := hc
  have hh : prefixWeight m u v ≤ charge m j u x := by
    have h := Finset.single_le_sum (s:=redCompositions j)
      (fun w _ => single_charge_nonneg hmu j x w) hred
    rw [if_pos hc'] at h
    exact h
  exact (hw.trans hh).trans (Finset.single_le_sum (fun i _ => charge_nonneg hmu i x)
    (Finset.mem_range.mpr (by omega : j < t+1)))

lemma direct_geom {B₀ : ℝ} (hb : 1.05 ≤ B₀) (t : ℕ) :
    (∑ j ∈ Finset.range (t+1), B₀^j) ≤ 21 * B₀^t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [Finset.sum_range_succ,pow_succ]
    linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ B₀^t from pow_nonneg (by linarith) _)]

lemma sum_extra {a m : ℕ} {u : ℝ} (ha : 0 < a) (hmu : Admissible m u) (X t : ℕ) :
    (∑ x ∈ extraStarts a X t, u^clusters m t x) ≤ 336*(t:ℝ)*directBase m u^t := by
  have hpos : 0 < directBase m u := by linarith [direct_base_lower hmu]
  calc
    _ ≤ ∑ x ∈ extraStarts a X t, ∑ j ∈ Finset.range (t+1), charge m j u x :=
      Finset.sum_le_sum fun _ hx => charge_covers ha hmu hx
    _ ≤ ∑ j ∈ Finset.range (t+1), 16*(t:ℝ)*directBase m u^j := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum ?_
      intro j hj
      have hj' : (j:ℝ) ≤ t := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact (charge_sum hmu _ j).trans
        ((mul_le_mul_of_nonneg_right hj' (show 0 ≤ 16*directBase m u^j by positivity)).trans_eq
          (by ring))
    _ ≤ 16*(t:ℝ)*(21*directBase m u^t) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (direct_geom (direct_base_lower hmu) t) (by positivity)
    _ = _ := by ring

/-- Theorem 18, (56), with the absolute constant 336.
    No appeal to the phase estimates or to a subspace theorem occurs here. -/
theorem paper_eq_fifty_six {a t m : ℕ} {u : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hm : 3 ≤ m) (hu : 0 ≤ u) (hu' : u ≤ 1) (X : ℕ) :
    |weightedCount a X t m u - (X:ℝ)*positiveRef m t u| ≤
      336*(1+(t:ℝ))*two (aStar*t)*criticalR m u^t := by
  have hmu : Admissible m u := ⟨hm,hu,hu'⟩
  have he : weightedCount a X t m u =
      (∑ x ∈ extraStarts a X t, u^clusters m t x) + linearWeight a X t m u :=
    (Finset.sum_sdiff (f:=fun x => u^clusters m t x) (linear_subset a X t)).symm
  have hs : 0 ≤ ∑ x ∈ extraStarts a X t, u^clusters m t x :=
    Finset.sum_nonneg fun x _ => pow_nonneg hu _
  have hbig := sum_extra ha hmu X t
  rw [directBase_pow] at hbig
  have hbound := linear_count_bound ha ht hmu X
  have hmain : |linearWeight a X t m u - X*positiveRef m t u| ≤
      128*two (aStar*t)*criticalR m u^t := by
    refine hbound.trans ?_
    exact (mul_le_mul_of_nonneg_left (positiveRef_upper hmu t)
      (show 0 ≤ 16*two (aStar*t) from mul_nonneg (by norm_num) (two_pos _).le)).trans_eq
        (by ring)
  have hp := mul_nonneg (two_pos (aStar*t)).le (pow_pos (criticalR_pos m u) t).le
  have hp' := mul_nonneg (Nat.cast_nonneg t : 0 ≤ (t:ℝ)) hp
  obtain ⟨h₁,h₂⟩ := abs_le.mp hmain
  rw [he,abs_le]
  constructor <;> linarith

lemma rootZ_one {m : ℕ} (hm : 3 ≤ m) : rootZ m 1 = q := by
  have ha : Admissible m 1 := ⟨hm,zero_le_one,le_rfl⟩
  have hb : balance m 1 q = 0 := by simp [balance,freeBalance,q_formula]
  exact (critical_root_exists ha).unique (critical_spec ha) ⟨q_pos,q_lt_one,hb⟩

lemma criticalR_one {m : ℕ} (hm : 3 ≤ m) : criticalR m 1 = R := by
  have he : 1-q = p := by linarith [pq]
  simp only [criticalR,rootZ_one hm,partitionZ,sub_self,zero_mul,sub_zero,mul_one,he,R]

theorem direct_unrestricted {a t : ℕ} (ha : 0 < a) (ht : 0 < t) (X : ℕ) :
    |((survivors a X t).card:ℝ) - (X:ℝ)*positiveRef 3 t 1| ≤
      336*(1+(t:ℝ))*two (aStar*t)*R^t := by
  have h := paper_eq_fifty_six ha ht (m:=3) le_rfl zero_le_one le_rfl X
  rw [weighted_one,criticalR_one le_rfl] at h
  exact h

end Hailstone
end

/-! # 19 · DirectLimit.lean -/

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

/-! # 20 · Binary.lean -/

/-!
# Waiting-state binary estimate, §5, Lemma 7, equation (22)
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.
State l means l possible positions remain for the next one. The
transition from state 1 on the zero branch has weight zero. We assign
it state 1 so all functions are total.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone
namespace Binary

def spanSum (z : ℝ) (l : ℕ) : ℝ := ∑ i ∈ Finset.range l, z^i
def chance (z : ℝ) (l : ℕ) : ℝ := 1/spanSum z l
def bias (z : ℝ) (l : ℕ) : ℝ := |2*chance z l-1|
def jump (m l : ℕ) (b : Bool) := if b then m else max 1 (l-1)
def bitMass (z : ℝ) (l : ℕ) (b : Bool) := if b then chance z l else 1-chance z l

def MeanBias (m : ℕ) (z lam : ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → l ≤ m →
    chance z l * bias z m + (1-chance z l)*bias z (max 1 (l-1)) ≤ lam

def Window (z : ℝ) : Prop := 1/2 ≤ z ∧ z ≤ 3/5

lemma Window.pos {z : ℝ} (hz : Window z) : 0 < z := by linarith [hz.1]

lemma span_mono {z : ℝ} (hz : Window z) {i j : ℕ} (h : i ≤ j) :
    spanSum z i ≤ spanSum z j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun n _ _ => (pow_pos hz.pos n).le)

lemma span_positive {z : ℝ} (hz : Window z) {l : ℕ} (hl : 1 ≤ l) :
    0 < spanSum z l := lt_of_lt_of_le (by simp [spanSum]) (span_mono hz hl)

lemma chance_bounds {z : ℝ} (hz : Window z) {l : ℕ} (hl : 1 ≤ l) :
    0 < chance z l ∧ chance z l ≤ 1 := by
  have hp := span_positive hz hl
  have he : 1 ≤ spanSum z l := by simpa [spanSum] using span_mono hz hl
  exact ⟨one_div_pos.mpr hp,(div_le_one hp).mpr he⟩

lemma bitMass_nonneg {z : ℝ} (hz : Window z) {l : ℕ} (hl : 1 ≤ l) (b : Bool) :
    0 ≤ bitMass z l b := by
  obtain ⟨hp,hu⟩ := chance_bounds hz hl
  unfold bitMass
  split
  · exact hp.le
  · exact sub_nonneg.mpr hu

@[simp] lemma chance_one (z : ℝ) : chance z 1 = 1 := by simp [chance,spanSum]
@[simp] lemma bias_one (z : ℝ) : bias z 1 = 1 := by norm_num [bias]
lemma chance_two (z : ℝ) : chance z 2 = 1/(1+z) := by
  simp [chance,spanSum,Finset.sum_range_succ]

lemma bias_nonneg (z : ℝ) (l : ℕ) : 0 ≤ bias z l := abs_nonneg _

lemma bias_le_one {z : ℝ} (hz : Window z) {l : ℕ} (hl : 1 ≤ l) :
    bias z l ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := chance_bounds hz hl
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma bias_after_two {z : ℝ} (hz : Window z) {l : ℕ} (hl : 2 ≤ l) :
    bias z l ≤ 1/3 := by
  have hs := span_positive hz (show 1 ≤ l by omega)
  have hge : 1+z ≤ spanSum z l := by
    have he : spanSum z 2 = 1+z := by simp [spanSum,Finset.sum_range_succ]
    exact he.ge.trans (span_mono hz hl)
  have hle : spanSum z l*(1-z) ≤ 1 := by
    have he : spanSum z l*(z-1) = z^l-1 := geom_sum_mul z l
    linarith [(pow_pos hz.pos l).le]
  have h₀ : 2/5 ≤ chance z l := by
    apply (le_div_iff₀ hs).mpr
    have hh := mul_le_mul_of_nonneg_left (show 2/5 ≤ 1-z by linarith [hz.2]) hs.le
    linarith
  have h₁ : chance z l ≤ 2/3 := by
    apply (div_le_iff₀ hs).mpr
    linarith [hz.1]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma mean_bias_criterion {m : ℕ} {z lam : ℝ} (hm : 2 ≤ m) (hz : Window z)
    (hλ : 1/3 ≤ lam)
    (h2 : chance z 2*bias z m + (1-chance z 2)*1 ≤ lam) :
    MeanBias m z lam := by
  intro l hl _
  have htop := bias_after_two hz hm
  by_cases h₁ : l=1
  · subst l
    simpa using htop.trans hλ
  by_cases he : l=2
  · subst l
    rw [show max 1 (2-1:ℕ) = 1 by decide,bias_one]
    exact h2
  have hnext := bias_after_two hz (show 2 ≤ max 1 (l-1) by omega)
  obtain ⟨hp,hu⟩ := chance_bounds hz hl
  linarith [mul_le_mul_of_nonneg_left htop hp.le,
    mul_le_mul_of_nonneg_left hnext (sub_nonneg.mpr hu)]

lemma bias_two_step {m : ℕ} {z : ℝ} (hz : Window z) :
    chance z 2*bias z m + (1-chance z 2)*1 = (bias z m + z)/(1+z) := by
  have hp : 0 < 1+z := by linarith [hz.1]
  rw [chance_two]
  field_simp <;> ring

theorem mean_generic {m : ℕ} {z : ℝ} (hm : 2 ≤ m) (hz : Window z) :
    MeanBias m z (2/3) := by
  apply mean_bias_criterion hm hz (by norm_num)
  rw [bias_two_step hz,div_le_iff₀ (by linarith [hz.1] : 0 < 1+z)]
  linarith [bias_after_two hz hm,hz.2]

lemma special_window {m : ℕ} (hm : 3 ≤ m) :
    Window (rM m) ∧ rM m < 0.527 := by
  have hp := root_pos m
  have h₁ := root_mono (by decide : 0 < (3:ℕ)) hm
  have h₂ := root_lt_one (m:=m) (by omega)
  have h₃ : rM m < 0.527 :=
    (div_lt_iff₀ (by positivity : 0 < 2*omegaM m)).mpr (by linarith [omega_three.1])
  refine ⟨⟨?_,by linarith⟩,h₃⟩
  exact (le_div_iff₀ (by positivity : 0 < 2*omegaM m)).mpr (by linarith)

lemma top_bias {m : ℕ} (hm : 3 ≤ m) : bias (rM m) m ≤ 0.11 := by
  have hs := (special_window hm).1
  have hω := root_pos m
  have hZ : rM m * spanSum (rM m) m = omegaM m := by
    rw [← Z_root (m:=m) (by omega)]
    unfold spanSum Z
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (pow_succ' _ _).symm
  have he : chance (rM m) m = 1/(2*omegaM m^2) := by
    have hh : spanSum (rM m) m = 2*omegaM m^2 := by
      have h' : 1/(2*omegaM m)*spanSum (rM m) m = omegaM m := hZ
      field_simp at h'
      linarith
    rw [chance,hh]
  have hl := omega_three.1.trans_le (root_mono (by decide) hm)
  have hu := root_lt_one (m:=m) (by omega)
  have h₀ : 1/2 ≤ chance (rM m) m := by
    rw [he,le_div_iff₀ (by positivity)]
    nlinarith [pow_le_one₀ hω.le hu.le (n:=2)]
  have h₁ : chance (rM m) m ≤ 0.555 := by
    rw [he,div_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.94966) hl.le 2]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem mean_special {m : ℕ} (hm : 3 ≤ m) : MeanBias m (rM m) 0.42 := by
  obtain ⟨hz,hz'⟩ := special_window hm
  apply mean_bias_criterion (by omega) hz (by norm_num)
  rw [bias_two_step hz,div_le_iff₀ (by linarith [hz.1] : 0 < 1+rM m)]
  linarith [top_bias hm,hz']

/-! ## A single independent column and its parity -/

abbrev State (r : ℕ) := Fin r → ℕ
abbrev Column (r : ℕ) := Fin r → Bool
abbrev Coeff (r : ℕ) := Fin r → ℤ

variable {r : ℕ}

def Allowed (m : ℕ) (S : State r) : Prop := ∀ i, 1 ≤ S i ∧ S i ≤ m
def step (m : ℕ) (S : State r) (c : Column r) : State r := fun i => jump m (S i) (c i)
def columnMass (z : ℝ) (S : State r) (c : Column r) := ∏ i, bitMass z (S i) (c i)
def potential (z : ℝ) (S : State r) := 1 + ∏ i, bias z (S i)
def oddCoeff (A : Coeff r) : Prop := ∀ i, Odd (A i)

lemma allowed_step {m : ℕ} (hm : 2 ≤ m) {S : State r} (hs : Allowed m S) (c : Column r) :
    Allowed m (step m S c) := by
  intro i
  obtain ⟨hl,hu⟩ := hs i
  unfold step jump
  split <;> omega

lemma column_nonneg {m : ℕ} {z : ℝ} (hz : Window z)
    {S : State r} (hs : Allowed m S) (c : Column r) : 0 ≤ columnMass z S c :=
  Finset.prod_nonneg (fun i _ => bitMass_nonneg hz (hs i).1 _)

lemma factor_column (S : State r) (z : ℝ) (g : Fin r → Bool → ℝ) :
    (∑ c : Column r, columnMass z S c * ∏ i, g i (c i)) =
      ∏ i, (chance z (S i) * g i true + (1-chance z (S i)) * g i false) := by
  have he := Fintype.prod_sum (fun i : Fin r => fun b : Bool => bitMass z (S i) b * g i b)
  simpa only [columnMass,Finset.prod_mul_distrib,Fintype.sum_bool,bitMass,
    Bool.false_eq_true,↓reduceIte] using he.symm

lemma column_total (S : State r) (z : ℝ) : (∑ c : Column r, columnMass z S c) = 1 := by
  simpa using factor_column S z (fun _ _ => 1)

lemma potential_bounds {m : ℕ} {z : ℝ} (hz : Window z) {S : State r} (hs : Allowed m S) :
    1 ≤ potential z S ∧ potential z S ≤ 2 := by
  have hlo : 0 ≤ ∏ i, bias z (S i) := Finset.prod_nonneg fun _ _ => bias_nonneg _ _
  have hhi : (∏ i, bias z (S i)) ≤ ∏ _i : Fin r, (1:ℝ) :=
    Finset.prod_le_prod (fun _ _ => bias_nonneg _ _) (fun i _ => bias_le_one hz (hs i).1)
  rw [Finset.prod_const_one] at hhi
  unfold potential
  constructor <;> linarith

def sign (x : ℤ) : ℝ := if Even x then 1 else -1

lemma sign_add (x y : ℤ) : sign (x+y) = sign x * sign y := by
  by_cases hx : Even x <;> by_cases hy : Even y <;> simp [sign,Int.even_add,hx,hy]

lemma sign_sum (s : Finset (Fin r)) (g : Fin r → ℤ) :
    sign (∑ i ∈ s, g i) = ∏ i ∈ s, sign (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [sign]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, sign_add,ih]

def headValue (A : Coeff r) (f : ℕ) (c : Column r) : ℤ :=
  ∑ i, if c i then A i * (3:ℤ)^f else 0

def headEvent (A : Coeff r) (f : ℕ) (y : ℤ) (c : Column r) : Prop :=
  2 ∣ y - headValue A f c

lemma parity_product {A : Coeff r} (hA : oddCoeff A) (f : ℕ) (c : Column r) :
    sign (headValue A f c) = ∏ i, (if c i then (-1:ℝ) else 1) := by
  rw [headValue,sign_sum]
  refine Finset.prod_congr rfl ?_
  intro i _
  have h : Odd (A i * (3:ℤ)^f) := (hA i).mul (show Odd (3:ℤ) by exact ⟨1,rfl⟩).pow
  cases hb : c i <;> simp [sign,Int.not_even_iff_odd.mpr h]

lemma parity_average {A : Coeff r} (hA : oddCoeff A) (f : ℕ) (S : State r) (z : ℝ) :
    (∑ c : Column r, columnMass z S c * sign (headValue A f c)) =
      ∏ i, (1-2*chance z (S i)) := by
  simp only [parity_product hA]
  rw [factor_column S z (fun _ b => if b then (-1:ℝ) else 1)]
  refine Finset.prod_congr rfl ?_
  intro i _
  norm_num <;> ring

lemma parity_indicator (y h : ℤ) :
    2*(if 2 ∣ y-h then (1:ℝ) else 0) = 1+sign y*sign h := by
  rw [← even_iff_two_dvd,Int.even_sub]
  by_cases hy : Even y <;> by_cases hh : Even h <;> norm_num [sign,hy,hh]

lemma head_bound {A : Coeff r} (hA : oddCoeff A) (f : ℕ) (y : ℤ) (S : State r) (z : ℝ) :
    (∑ c : Column r, columnMass z S c * (if headEvent A f y c then 1 else (0:ℝ))) ≤
      potential z S / 2 := by
  let F := ∏ i, (1-2*chance z (S i))
  have he : 2*(∑ c : Column r, columnMass z S c *
      (if headEvent A f y c then 1 else (0:ℝ))) = 1+sign y*F := by
    calc
      _ = ∑ c : Column r, (columnMass z S c +
          sign y*(columnMass z S c * sign (headValue A f c))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro c _
        rw [mul_left_comm (2:ℝ),headEvent,parity_indicator]
        ring
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,column_total,parity_average hA] <;> rfl
  have hF : |F| = ∏ i, bias z (S i) := by
    rw [show F = ∏ i, (1-2*chance z (S i)) from rfl,Finset.abs_prod]
    exact Finset.prod_congr rfl fun i _ => abs_sub_comm _ _
  have hs : sign y * F ≤ |F| := by
    unfold sign
    split
    · simpa using le_abs_self F
    · simpa using neg_le_abs F
  unfold potential
  linarith

lemma next_bias_bound {m : ℕ} {z lam : ℝ} (hz : Window z) (hλ : MeanBias m z lam)
    {S : State r} (hs : Allowed m S) :
    (∑ c : Column r, columnMass z S c * (∏ i, bias z (step m S c i))) ≤ lam^r := by
  have he := factor_column S z (fun i b => bias z (jump m (S i) b))
  unfold step
  rw [he]
  calc
    _ ≤ ∏ _i : Fin r, lam := by
      refine Finset.prod_le_prod ?_ ?_
      · intro i _
        obtain ⟨h₁,h₂⟩ := chance_bounds hz (hs i).1
        exact add_nonneg (mul_nonneg h₁.le (bias_nonneg _ _))
          (mul_nonneg (sub_nonneg.mpr h₂) (bias_nonneg _ _))
      · intro i _; exact hλ (S i) (hs i).1 (hs i).2
    _ = _ := by simp

lemma tilted_head_bound {m : ℕ} {z lam : ℝ} (hz : Window z) (hlam : 0 ≤ lam)
    (hλ : MeanBias m z lam) {S : State r} (hs : Allowed m S)
    {A : Coeff r} (hA : oddCoeff A) (f : ℕ) (y : ℤ) :
    (∑ c : Column r, columnMass z S c *
      (if headEvent A f y c then potential z (step m S c) else 0)) ≤
      (1/2 + lam^r) * potential z S := by
  have hB := next_bias_bound hz hλ hs
  have hE := head_bound hA f y S z
  have hpot := (potential_bounds hz hs).1
  calc
    _ ≤ ∑ c : Column r, (columnMass z S c * (if headEvent A f y c then 1 else 0) +
        columnMass z S c * (∏ i, bias z (step m S c i))) := by
      refine Finset.sum_le_sum ?_
      intro c _
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (column_nonneg hz hs c)
      by_cases h : headEvent A f y c
      · rw [if_pos h,if_pos h,potential] <;> exact le_rfl
      · rw [if_neg h,if_neg h,zero_add]
        exact Finset.prod_nonneg fun i _ => bias_nonneg _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      linarith [le_mul_of_one_le_right (pow_nonneg hlam r) hpot]

/-! ## Reading the residue one column at a time

Multiply ψ(w) by 3^f, an odd unit mod 2^f.  The resulting integer
is 3^(f-K) B(w), with B as in (2).  Both sides of the congruence
are scaled by the same unit.
-/

def scaledPsi (w : Word) : ℤ := (3:ℤ)^zeros w * (offset w:ℤ)

def scaledSummand (w : Word) (i : ℕ) : ℕ :=
  if w[i]? = some true then 2^i * 3^(w.length-1-ones (w.take i)) else 0

lemma earlier_ones {w : Word} {i : ℕ} (h : w[i]? = some true) :
    ones (w.take i)+1 ≤ ones w := by
  induction w generalizing i with
  | nil => simp at h
  | cons b w ih =>
    cases i with
    | zero =>
      have hb : b=true := by simpa using h
      simp [hb]
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      have hp := ih h
      rw [List.take_succ_cons]
      cases b <;> simp only [ones_false,ones_true] <;> omega

/-- The displayed sum defining ψ, after clearing the powers of three. -/
lemma scaledPsi_sum (w : Word) :
    scaledPsi w = ((∑ i ∈ Finset.range w.length, scaledSummand w i : ℕ):ℤ) := by
  have he : 3^zeros w * offset w = ∑ i ∈ Finset.range w.length, scaledSummand w i := by
    rw [offset_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases h : w[i]? = some true
    · have h₀ := earlier_ones h
      have h₁ := counts w
      have e : w.length-1-ones (w.take i) = zeros w + (ones w-1-ones (w.take i)) := by
        omega
      rw [scaledSummand,offsetTerm,if_pos h,if_pos h,e,pow_add]
      ring
    · simp [scaledSummand,offsetTerm,h]
  rw [scaledPsi,← he]
  push_cast
  <;> rfl

lemma scaledPsi_cons (b : Bool) (w : Word) :
    scaledPsi (b::w) = (if b then (3:ℤ)^w.length else 0) +
      2*(if b then (1:ℤ) else 3)*scaledPsi w := by
  cases b with
  | false =>
    simp only [scaledPsi,zeros_false,offset,Bool.false_eq_true,↓reduceIte,
      add_zero,pow_succ]
    push_cast
    ring
  | true =>
    simp only [scaledPsi,zeros_true,offset,↓reduceIte]
    rw [← counts w,pow_add]
    push_cast
    ring

abbrev Rows (r : ℕ) := Fin r → Word
def prepend (c : Column r) (v : Rows r) : Rows r := fun i => c i :: v i
def linear (A : Coeff r) (v : Rows r) : ℤ := ∑ i, A i * scaledPsi (v i)
def update (A : Coeff r) (c : Column r) : Coeff r :=
  fun i => A i * if c i then 1 else 3

lemma odd_update {A : Coeff r} (hA : oddCoeff A) (c : Column r) :
    oddCoeff (update A c) := by
  intro i
  unfold update
  refine (hA i).mul ?_
  cases e : c i
  · exact ⟨1,rfl⟩
  · exact ⟨0,rfl⟩

lemma linear_prepend (A : Coeff r) (c : Column r) {v : Rows r} {f : ℕ}
    (hv : ∀ i, (v i).length = f) :
    linear A (prepend c v) = headValue A f c + 2*linear (update A c) v := by
  rw [linear,headValue,linear,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [prepend,scaledPsi_cons,hv i,update]
  cases h : c i <;> simp <;> ring

def test (f : ℕ) (A : Coeff r) (y : ℤ) (v : Rows r) : ℝ :=
  if (2:ℤ)^f ∣ y-linear A v then 1 else 0

lemma mod_step (f : ℕ) (y h w : ℤ) :
    (2:ℤ)^(f+1) ∣ y-(h+2*w) ↔ 2 ∣ y-h ∧ (2:ℤ)^f ∣ (y-h)/2 - w := by
  rw [pow_succ']
  have he (hd : 2 ∣ y-h) : y-(h+2*w) = 2*((y-h)/2-w) := by
    rw [mul_sub,Int.mul_ediv_cancel' hd]
    ring
  constructor
  · intro hp
    have hs : 2 ∣ y-(h+2*w) := dvd_trans (dvd_mul_right _ _) hp
    have hh : 2 ∣ y-h := by
      simpa only [show y-(h+2*w)+2*w = y-h by ring] using
        Int.dvd_add hs (dvd_mul_right (2:ℤ) w)
    rw [he hh] at hp
    exact ⟨hh,(Int.mul_dvd_mul_iff_left (by norm_num : (2:ℤ) ≠ 0)).mp hp⟩
  · rintro ⟨hh,hp⟩
    rw [he hh]
    exact mul_dvd_mul_left 2 hp

lemma test_prepend (A : Coeff r) (y : ℤ) (c : Column r) {v : Rows r} {f : ℕ}
    (hv : ∀ i, (v i).length=f) :
    test (f+1) A y (prepend c v) =
      if headEvent A f y c then test f (update A c) ((y-headValue A f c)/2) v else 0 := by
  simp only [test, linear_prepend A c hv, mod_step, headEvent]
  by_cases h : 2 ∣ y-headValue A f c <;> simp [h]

/-- Iterated finite expectation, starting with the least significant
    column. Functions are evaluated only on r words of length f. -/
def columnExpectation (m : ℕ) (z : ℝ) :
    ℕ → State r → (Rows r → ℝ) → ℝ
  | 0, _, g => g (fun _ => [])
  | f+1, S, g => ∑ c : Column r, columnMass z S c *
      columnExpectation m z f (step m S c) (fun v => g (prepend c v))

lemma expectation_support (m : ℕ) (z : ℝ) (f : ℕ) (S : State r) (g h : Rows r → ℝ)
    (he : ∀ v : Rows r, (∀ i, (v i).length = f) → g v = h v) :
    columnExpectation m z f S g = columnExpectation m z f S h := by
  induction f generalizing S g h with
  | zero => exact he _ (fun _ => rfl)
  | succ f ih =>
    rw [columnExpectation,columnExpectation]
    refine Finset.sum_congr rfl ?_
    intro c _
    refine congrArg (fun b : ℝ => columnMass z S c * b) (ih _ _ _ ?_)
    intro v hv
    exact he _ (fun i => by simp [prepend,hv i])

lemma expectation_constant (m : ℕ) (z : ℝ) (f : ℕ) (S : State r) (a : ℝ) :
    columnExpectation m z f S (fun _ => a) = a := by
  induction f generalizing S with
  | zero => rfl
  | succ f ih =>
    rw [columnExpectation]
    simp only [ih,← Finset.sum_mul,column_total,one_mul]

lemma prob_step (m f : ℕ) (z : ℝ) (S : State r) (A : Coeff r) (y : ℤ) :
    columnExpectation m z (f+1) S (test (f+1) A y) =
      ∑ c : Column r, columnMass z S c * (if headEvent A f y c then
        columnExpectation m z f (step m S c)
          (test f (update A c) ((y-headValue A f c)/2)) else 0) := by
  rw [columnExpectation]
  refine Finset.sum_congr rfl ?_
  intro c _
  apply congrArg (fun b : ℝ => columnMass z S c * b)
  by_cases h : headEvent A f y c
  · rw [if_pos h]
    apply expectation_support
    intro v hv
    rw [test_prepend A y c hv,if_pos h]
  · rw [if_neg h]
    refine Eq.trans ?_ (expectation_constant m z f (step m S c) 0)
    apply expectation_support
    intro v hv
    rw [test_prepend A y c hv,if_neg h]

/-! ## Iteration and equation (22) -/

lemma probability_potential {m : ℕ} {z lam : ℝ} (hm : 2 ≤ m) (hz : Window z)
    (hlam : 0 ≤ lam) (hλ : MeanBias m z lam) (f : ℕ)
    {S : State r} (hs : Allowed m S) {A : Coeff r} (hA : oddCoeff A) (y : ℤ) :
    columnExpectation m z f S (test f A y) ≤
      (1/2+lam^r)^f * potential z S := by
  induction f generalizing S A y with
  | zero =>
    rw [columnExpectation,pow_zero,one_mul]
    refine le_trans ?_ (potential_bounds hz hs).1
    unfold test
    split <;> norm_num
  | succ f ih =>
    let B₀ := (1/2+lam^r)^f
    have hp : 0 ≤ B₀ := by unfold B₀; positivity
    rw [prob_step]
    calc
      _ ≤ B₀ * ∑ c : Column r, columnMass z S c *
          (if headEvent A f y c then potential z (step m S c) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum ?_
        intro c _
        rw [mul_left_comm B₀]
        refine mul_le_mul_of_nonneg_left ?_ (column_nonneg hz hs c)
        by_cases h : headEvent A f y c
        · rw [if_pos h,if_pos h]
          exact ih (allowed_step hm hs c) (odd_update hA c) _
        · rw [if_neg h,if_neg h,mul_zero] <;> exact le_rfl
      _ ≤ B₀*((1/2+lam^r)*potential z S) :=
        mul_le_mul_of_nonneg_left (tilted_head_bound hz hlam hλ hs hA f y) hp
      _ = _ := by rw [pow_succ, mul_assoc] <;> rfl

/-- Probability for ψ(w) at the specified integer residue. The test
    multiplies the target and the sum by the same odd unit 3^f. -/
def residueProbability (m f : ℕ) (z : ℝ) (S : State r) (A : Coeff r) (target : ℤ) :=
  columnExpectation m z f S (test f A ((3:ℤ)^f * target))

/-- Lemma 7. Multiplying (22) by 2^f makes the exponent convention
    explicit even at f = 0. The symbol r counts the independent copies. -/
theorem paper_eq_twenty_two {m : ℕ} {z lam : ℝ} (hm : 2 ≤ m) (hz : Window z)
    (hlam : 0 ≤ lam) (hλ : MeanBias m z lam) (f : ℕ)
    {S : State r} (hs : Allowed m S) {A : Coeff r} (hA : oddCoeff A) (target : ℤ) :
    (2:ℝ)^f * residueProbability m f z S A target ≤ 2*(1+2*lam^r)^f := by
  have hb := probability_potential hm hz hlam hλ f hs hA ((3:ℤ)^f*target)
  have hu := (potential_bounds hz hs).2
  calc
    _ ≤ (2:ℝ)^f*((1/2+lam^r)^f*potential z S) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (2:ℝ)^f*((1/2+lam^r)^f*2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity)
    _ = _ := by
      rw [← mul_assoc,← mul_pow,show (2:ℝ)*(1/2+lam^r)=1+2*lam^r by ring,mul_comm]

theorem binary_general {m : ℕ} {z : ℝ} (hm : 2 ≤ m) (hz : Window z) (f : ℕ)
    {S : State r} (hs : Allowed m S) {A : Coeff r} (hA : oddCoeff A) (target : ℤ) :
    (2:ℝ)^f * residueProbability m f z S A target ≤ 2*(1+2*(2/3:ℝ)^r)^f :=
  paper_eq_twenty_two hm hz (by norm_num) (mean_generic hm hz) f hs hA target

theorem binary_special {m : ℕ} (hm : 3 ≤ m) (f : ℕ)
    {S : State r} (hs : Allowed m S) {A : Coeff r} (hA : oddCoeff A) (target : ℤ) :
    (2:ℝ)^f * residueProbability m f (rM m) S A target ≤ 2*(1+2*(0.42:ℝ)^r)^f :=
  paper_eq_twenty_two (by omega) (special_window hm).1 (by norm_num) (mean_special hm)
    f hs hA target

end Binary
end Hailstone
end

/-! # 21 · IntervalMoment.lean -/

/-!
# The cyclic interval inequality, §5, Lemma 5
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.

The group is ZMod Q. For the paper specialize Q = 2^n_tot and N = 2^L.
The difference test "close" is the existence of two representatives
in [0,N) with the prescribed difference. This is distance less than N.
A block may use any common finite alphabet: pad missing symbols with mass zero.
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone
namespace IntervalMoment

variable {Q : ℕ} [NeZero Q]

def close (N : ℕ) (x : ZMod Q) : Prop :=
  ∃ i < N, ∃ j < N, x = (i:ZMod Q) - j

def onArc (N : ℕ) (b x : ZMod Q) : Prop :=
  ∃ i < N, x = b + (i:ZMod Q)

def pairCount (N : ℕ) (x : ZMod Q) : ℝ :=
  ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N,
    if x = (i:ZMod Q)-j then 1 else 0

def tent (N : ℕ) (x : ZMod Q) := pairCount N x / N

lemma pair_nonneg (N : ℕ) (x : ZMod Q) : 0 ≤ pairCount N x := by
  unfold pairCount
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num

lemma tent_nonneg (N : ℕ) (x : ZMod Q) : 0 ≤ tent N x :=
  div_nonneg (pair_nonneg _ _) (Nat.cast_nonneg _)

lemma pair_neg (N : ℕ) (x : ZMod Q) : pairCount N (-x) = pairCount N x := by
  unfold pairCount
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  have he : -x = (i:ZMod Q)-j ↔ x = (j:ZMod Q)-i := by
    rw [neg_eq_iff_eq_neg,neg_sub]
  rw [he]

lemma pair_upper {N : ℕ} (hN : N ≤ Q) (x : ZMod Q) : pairCount N x ≤ N := by
  calc
    _ ≤ ∑ _j ∈ Finset.range N, (1:ℝ) := by
      unfold pairCount
      refine Finset.sum_le_sum ?_
      intro j _
      by_cases he : ∃ i < N, x = (i:ZMod Q)-j
      · obtain ⟨i,hi,hx⟩ := he
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
        · rw [if_pos hx] <;> exact le_rfl
        · intro k hk hki
          apply if_neg
          intro hx'
          have hcast : (k:ZMod Q) = i := by
            calc
              _ = ((k:ZMod Q)-j)+j := (sub_add_cancel _ _).symm
              _ = _ := by rw [← hx',hx,sub_add_cancel]
          have hv := congrArg ZMod.val hcast
          rw [ZMod.val_natCast_of_lt ((Finset.mem_range.mp hk).trans_le hN),
            ZMod.val_natCast_of_lt (hi.trans_le hN)] at hv
          exact hki hv
      · have hz (i : ℕ) (hi : i ∈ Finset.range N) :
            (if x = (i:ZMod Q)-j then (1:ℝ) else 0) = 0 :=
          if_neg (fun heq => he ⟨i,Finset.mem_range.mp hi,heq⟩)
        rw [Finset.sum_eq_zero hz]
        exact zero_le_one
    _ = _ := by simp

lemma pair_lower {N d : ℕ} (hd : d ≤ N) :
    ((N-d:ℕ):ℝ) ≤ pairCount N (d:ZMod Q) := by
  let row (j : ℕ) : ℝ := ∑ i ∈ Finset.range N,
    if (d:ZMod Q) = (i:ZMod Q)-j then 1 else 0
  have hr (j : ℕ) : 0 ≤ row j :=
    Finset.sum_nonneg fun _ _ => by split <;> norm_num
  calc
    _ = ∑ _j ∈ Finset.range (N-d), (1:ℝ) := by simp
    _ ≤ ∑ j ∈ Finset.range (N-d), row j := by
      refine Finset.sum_le_sum ?_
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have he : (d:ZMod Q) = ((d+j:ℕ):ZMod Q)-j := by rw [Nat.cast_add,add_sub_cancel_right]
      have hterm := Finset.single_le_sum
        (f:=fun i : ℕ => if (d:ZMod Q) = (i:ZMod Q)-j then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) (Finset.mem_range.mpr (by omega : d+j < N))
      rw [if_pos he] at hterm
      exact hterm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.sub_le N d)) (fun j _ _ => hr j)

lemma tent_support {N : ℕ} (hp : 0 < N) (hN : N ≤ Q) (x : ZMod Q) :
    tent N x ≤ if close N x then 1 else 0 := by
  by_cases h : close N x
  · rw [if_pos h,tent,div_le_one (by exact_mod_cast hp)]
    exact pair_upper hN x
  · rw [if_neg h,tent]
    have he : pairCount N x = 0 := by
      refine Finset.sum_eq_zero ?_
      intro j hj
      refine Finset.sum_eq_zero ?_
      intro i hi
      exact if_neg (fun heq => h ⟨i,Finset.mem_range.mp hi,j,Finset.mem_range.mp hj,heq⟩)
    rw [he,zero_div] <;> exact le_rfl

lemma tent_majorant {N : ℕ} (hp : 0 < N) (b x : ZMod Q) :
    (if onArc N b x then (1:ℝ) else 0) ≤ 2*tent N (x-(b+(↑(N/2):ZMod Q))) := by
  have hpos : 0 < (N:ℝ) := by exact_mod_cast hp
  by_cases h : onArc N b x
  · rw [if_pos h]
    obtain ⟨i,hi,hx⟩ := h
    rw [hx,add_sub_add_left_eq_sub,tent,← mul_div_assoc,le_div_iff₀ hpos]
    have hlow (d : ℕ) (hd : 2*d ≤ N) : (N:ℝ) ≤ 2*pairCount N (d:ZMod Q) := by
      have he : (N:ℝ) ≤ 2*((N-d:ℕ):ℝ) := by
        exact_mod_cast (show N ≤ 2*(N-d) by omega)
      linarith [pair_lower (Q:=Q) (show d ≤ N by omega)]
    rcases le_total (N/2) i with h₁|h₁
    · rw [← Nat.cast_sub h₁,one_mul]
      exact hlow _ (by omega)
    · rw [← neg_sub,← Nat.cast_sub h₁,pair_neg,one_mul]
      exact hlow _ (by omega)
  · rw [if_neg h]
    exact mul_nonneg (by norm_num) (tent_nonneg _ _)

/-! ## Fourier series of the discrete tent -/

def phase (k x : ZMod Q) : ℂ := ZMod.stdAddChar (k*x)

@[simp] lemma phase_zero (k : ZMod Q) : phase k 0 = 1 := by
  rw [phase,mul_zero,AddChar.map_zero_eq_one]

lemma phase_add (k x y : ZMod Q) : phase k (x+y) = phase k x * phase k y := by
  rw [phase,mul_add,AddChar.map_add_eq_mul] <;> rfl

lemma norm_phase (k x : ZMod Q) : ‖phase k x‖ = 1 := by
  rw [phase,ZMod.stdAddChar_apply,Circle.norm_coe]

lemma norm_squared (w : ℂ) : ((‖w‖^2:ℝ):ℂ) = conj w * w := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]

lemma phase_neg (k x : ZMod Q) : phase k (-x) = conj (phase k x) := by
  have hn : phase k x ≠ 0 := by
    intro h
    have := norm_phase k x
    rw [h,norm_zero] at this
    norm_num at this
  apply mul_right_cancel₀ hn
  rw [← phase_add,neg_add_cancel,phase_zero,← norm_squared,norm_phase]
  norm_num

lemma phase_sub (k x y : ZMod Q) : phase k (x-y) = phase k x * conj (phase k y) := by
  rw [sub_eq_add_neg,phase_add,phase_neg]

lemma phase_sum {ι : Type} (s : Finset ι) (k : ZMod Q) (x : ι → ZMod Q) :
    phase k (∑ i ∈ s, x i) = ∏ i ∈ s, phase k (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha,phase_add,ih]

lemma orthogonal (x : ZMod Q) :
    (∑ k : ZMod Q, phase k x) = if x=0 then (Q:ℂ) else 0 := by
  simpa only [phase,ZMod.card] using AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar Q)

def arcFourier (N : ℕ) (k : ZMod Q) := ∑ i ∈ Finset.range N, phase k (i:ZMod Q)
def spectralWeight (N : ℕ) (k : ZMod Q) := ‖arcFourier N k‖^2 / ((N:ℝ)*Q)

lemma spectral_nonneg (N : ℕ) (k : ZMod Q) : 0 ≤ spectralWeight N k := by
  unfold spectralWeight
  positivity

lemma spectrum_expand (N : ℕ) (x k : ZMod Q) :
    ((‖arcFourier N k‖^2:ℝ):ℂ)*phase k x =
      ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N,
        phase k (x - ((i:ZMod Q)-j)) := by
  rw [norm_squared]
  unfold arcFourier
  rw [map_sum, Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [show x-((i:ZMod Q)-j)=x+j-i by abel, phase_sub,phase_add]
  ring

lemma spectrum_total (N : ℕ) (x : ZMod Q) :
    (∑ k : ZMod Q, ((‖arcFourier N k‖^2:ℝ):ℂ)*phase k x) =
      (pairCount N x:ℂ)*Q := by
  simp only [spectrum_expand]
  rw [Finset.sum_comm]
  unfold pairCount
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Finset.sum_comm,Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [orthogonal,sub_eq_zero]
  by_cases he : x = (i:ZMod Q)-j <;> simp [he]

lemma tent_fourier {N : ℕ} (hp : 0 < N) (x : ZMod Q) :
    (tent N x:ℂ) = ∑ k : ZMod Q, (spectralWeight N k:ℂ)*phase k x := by
  have hQ : (Q:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne Q)
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [spectralWeight,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,
    div_mul_eq_mul_div,← Finset.sum_div]
  rw [spectrum_total,tent,Complex.ofReal_div,Complex.ofReal_natCast]
  field_simp <;> ring

/-! ## Equal-exponent finite Hölder, including vanishing moments -/

lemma equal_AMGM {p : ℕ} (hp : 0 < p) (x : Fin p → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∏ i, x i) ≤ ∑ i, (p:ℝ)⁻¹ * (x i)^p := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hsum : (∑ _i : Fin p, (p:ℝ)⁻¹) = 1 := by simp [hp'.ne']
  have he := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin p => (p:ℝ)⁻¹) (fun i => (x i)^p) (fun _ _ => by positivity)
    hsum (fun i _ => pow_nonneg (hx i) p)
  have hpow (i : Fin p) : ((x i)^p)^((p:ℝ)⁻¹) = x i :=
    Real.pow_rpow_inv_natCast (hx i) hp.ne'
  simpa only [hpow] using he

lemma weighted_holder {p : ℕ} (hp : 0 < p) {ι : Type} [Fintype ι]
    (w : ι → ℝ) (g : Fin p → ι → ℝ) (E : Fin p → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hg : ∀ i k, 0 ≤ g i k)
    (he : ∀ i, 0 ≤ E i) (hm : ∀ i, (∑ k, w k*(g i k)^p) ≤ E i) :
    (∑ k, w k*∏ i, g i k) ≤ ∏ i, E i ^ ((p:ℝ)⁻¹) := by
  by_cases hzero : ∃ i, E i = 0
  · obtain ⟨i,hi⟩ := hzero
    have hz (k : ι) : w k*(∏ j, g j k) = 0 := by
      have ht : w k*(g i k)^p ≤ E i :=
        (Finset.single_le_sum (s:=Finset.univ) (f:=fun k => w k*(g i k)^p)
          (fun a _ => mul_nonneg (hw a) (pow_nonneg (hg i a) p)) (Finset.mem_univ k)).trans (hm i)
      by_cases hw' : w k = 0
      · rw [hw', zero_mul]
      have hh : g i k = 0 := by
        by_contra h
        have hpos := mul_pos (lt_of_le_of_ne (hw k) (Ne.symm hw'))
          (pow_pos (lt_of_le_of_ne (hg i k) (Ne.symm h)) p)
        linarith
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hh,mul_zero]
    rw [Finset.sum_eq_zero (fun k _ => hz k)]
    exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (he i) _
  have he' (i : Fin p) : 0 < E i := lt_of_le_of_ne (he i)
    (Ne.symm (fun h => hzero ⟨i,h⟩))
  let d (i : Fin p) := E i ^ ((p:ℝ)⁻¹)
  let h (i : Fin p) (k : ι) := g i k / d i
  have hd (i : Fin p) : 0 < d i := Real.rpow_pos_of_pos (he' i) _
  have hn (i : Fin p) (k : ι) : 0 ≤ h i k := div_nonneg (hg i k) (hd i).le
  have hd' (i : Fin p) : (d i)^p = E i := Real.rpow_inv_natCast_pow (he i) hp.ne'
  have hmoment (i : Fin p) : (∑ k, w k*(h i k)^p) ≤ 1 := by
    simp only [h,div_pow,hd',← mul_div_assoc,← Finset.sum_div]
    exact (div_le_one (he' i)).mpr (hm i)
  have hnorm : (∑ k, w k * ∏ i, h i k) ≤ 1 := by
    calc
      _ ≤ ∑ k, w k * ∑ i, (p:ℝ)⁻¹ * (h i k)^p :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (equal_AMGM hp (fun i => h i k) (fun i => hn i k)) (hw k)
      _ = ∑ i, (p:ℝ)⁻¹ * ∑ k, w k * (h i k)^p := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro i _
        exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
      _ ≤ ∑ _i : Fin p, (p:ℝ)⁻¹ := Finset.sum_le_sum fun i _ =>
        mul_le_of_le_one_right (by positivity) (hmoment i)
      _ = 1 := by simp [hp.ne']
  have hdprod : 0 < ∏ i, d i := Finset.prod_pos (fun i _ => hd i)
  simp only [h,Finset.prod_div_distrib,← mul_div_assoc,← Finset.sum_div] at hnorm
  exact (div_le_one hdprod).mp hnorm

/-! ## Expansion of the signed 2r-th moments -/

variable {α : Type} [Fintype α]

def transform (P : α → ℝ) (Y : α → ZMod Q) (k : ZMod Q) : ℂ :=
  ∑ i, (P i:ℂ) * phase k (Y i)

lemma weighted_tent {N : ℕ} (hp : 0 < N) (P : α → ℝ) (Y : α → ZMod Q) :
    ((∑ i, P i * tent N (Y i) : ℝ):ℂ) =
      ∑ k : ZMod Q, (spectralWeight N k:ℂ) * transform P Y k := by
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,tent_fourier hp,Finset.mul_sum,transform]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro k _
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def samplesWeight {r : ℕ} (P : α → ℝ) (u : Fin r → α) := ∏ i, P (u i)
def samplesSum {r : ℕ} (Y : α → ZMod Q) (u : Fin r → α) := ∑ i, Y (u i)

lemma repeated_transform (P : α → ℝ) (Y : α → ZMod Q) (k : ZMod Q) (r : ℕ) :
    transform (samplesWeight (r:=r) P) (samplesSum Y) k = (transform P Y k)^r := by
  have he := Fintype.prod_sum
    (fun _i : Fin r => fun x : α => (P x:ℂ) * phase k (Y x))
  simpa only [transform,samplesWeight,samplesSum,Complex.ofReal_prod,phase_sum,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using he.symm

lemma difference_transform (P : α → ℝ) (Y : α → ZMod Q) (k : ZMod Q) :
    transform (fun v : α × α => P v.1*P v.2) (fun v => Y v.1-Y v.2) k =
      transform P Y k * conj (transform P Y k) := by
  unfold transform
  rw [Fintype.sum_prod_type,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [Complex.ofReal_mul,phase_sub,map_mul,Complex.conj_ofReal]
  ring

abbrev PairSample (α : Type) (r : ℕ) := (Fin r → α) × (Fin r → α)

def pairedWeight (r : ℕ) (P : α → ℝ) (v : PairSample α r) :=
  samplesWeight P v.1 * samplesWeight P v.2
def signedSum (r : ℕ) (Y : α → ZMod Q) (v : PairSample α r) :=
  samplesSum Y v.1 - samplesSum Y v.2

def energy (N r : ℕ) (P : α → ℝ) (Y : α → ZMod Q) :=
  ∑ v : PairSample α r, pairedWeight r P v * (if close N (signedSum r Y v) then 1 else (0:ℝ))

lemma paired_nonneg (r : ℕ) {P : α → ℝ} (hp : ∀ a, 0 ≤ P a) (v : PairSample α r) :
    0 ≤ pairedWeight r P v :=
  mul_nonneg (Finset.prod_nonneg fun i _ => hp (v.1 i))
    (Finset.prod_nonneg fun i _ => hp (v.2 i))

lemma energy_nonneg (N r : ℕ) {P : α → ℝ} (hp : ∀ a, 0 ≤ P a) (Y : α → ZMod Q) :
    0 ≤ energy N r P Y :=
  Finset.sum_nonneg fun v _ => mul_nonneg (paired_nonneg r hp v) (by split <;> norm_num)

lemma signed_transform (P : α → ℝ) (Y : α → ZMod Q) (k : ZMod Q) (r : ℕ) :
    transform (pairedWeight r P) (signedSum r Y) k =
      ((‖transform P Y k‖^(2*r):ℝ):ℂ) := by
  have he := difference_transform (samplesWeight (r:=r) P) (samplesSum Y) k
  rw [repeated_transform] at he
  rw [Nat.mul_comm 2 r,pow_mul,← Complex.norm_pow,norm_squared,mul_comm]
  exact he

lemma moment_bound {N : ℕ} (hpos : 0 < N) (hN : N ≤ Q) (r : ℕ)
    {P : α → ℝ} (hp : ∀ a, 0 ≤ P a) (Y : α → ZMod Q) :
    (∑ k : ZMod Q, spectralWeight N k * ‖transform P Y k‖^(2*r)) ≤ energy N r P Y := by
  have he : (∑ k : ZMod Q, spectralWeight N k * ‖transform P Y k‖^(2*r)) =
      ∑ v : PairSample α r, pairedWeight r P v * tent N (signedSum r Y v) := by
    apply Complex.ofReal_inj.mp
    rw [weighted_tent hpos]
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,signed_transform]
  rw [he]
  refine Finset.sum_le_sum ?_
  intro v _
  exact mul_le_mul_of_nonneg_left (tent_support hpos hN _) (paired_nonneg _ hp v)

variable {p : ℕ}

def tupleWeight (P : Fin p → α → ℝ) (v : Fin p → α) := ∏ i, P i (v i)
def tupleSum (Y : Fin p → α → ZMod Q) (v : Fin p → α) := ∑ i, Y i (v i)

lemma product_transform (P : Fin p → α → ℝ) (Y : Fin p → α → ZMod Q)
    (k c : ZMod Q) :
    transform (tupleWeight P) (fun v => tupleSum Y v - c) k =
      (∏ i, transform (P i) (Y i) k) * conj (phase k c) := by
  have he := Fintype.prod_sum
    (fun i : Fin p => fun x : α => (P i x:ℂ) * phase k (Y i x))
  unfold transform
  rw [he,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro v _
  simp only [tupleWeight,tupleSum,Complex.ofReal_prod,phase_sub,phase_sum,
    Finset.prod_mul_distrib,mul_assoc]

lemma mean_tent_bound {N : ℕ} (hN : 0 < N) (P : Fin p → α → ℝ)
    (Y : Fin p → α → ZMod Q) (c : ZMod Q) :
    (∑ v, tupleWeight P v * tent N (tupleSum Y v-c)) ≤
      ∑ k : ZMod Q, spectralWeight N k * ∏ i, ‖transform (P i) (Y i) k‖ := by
  let L := ∑ v, tupleWeight P v * tent N (tupleSum Y v-c)
  have he : (L:ℂ) = ∑ k : ZMod Q, (spectralWeight N k:ℂ) *
      ((∏ i, transform (P i) (Y i) k)*conj (phase k c)) := by
    unfold L
    rw [weighted_tent hN]
    simp only [product_transform]
  calc
    _ ≤ ‖(L:ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ _ := by
      rw [he]
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum ?_
      intro k _
      rw [norm_mul,Complex.norm_of_nonneg (spectral_nonneg _ _),norm_mul,
        Complex.norm_prod,Complex.norm_conj,norm_phase,mul_one]
      <;> exact le_rfl

/-- Lemma 5. Block i is sampled with the given (possibly unnormalized)
    nonnegative weights. The reference event is the signed distance
    condition, with r plus and r minus signs in each block. -/
theorem paper_lemma_five {N r : ℕ} (hN : 0 < N) (hQ : N ≤ Q) (hr : 0 < r)
    (P : Fin (2*r) → α → ℝ) (Y : Fin (2*r) → α → ZMod Q)
    (hp : ∀ i a, 0 ≤ P i a) (b : ZMod Q) :
    (∑ v, tupleWeight P v * (if onArc N b (tupleSum Y v) then 1 else (0:ℝ))) ≤
      2*∏ i, energy N r (P i) (Y i) ^ ((↑(2*r:ℕ):ℝ)⁻¹) := by
  let c := b + (↑(N/2):ZMod Q)
  have hh := weighted_holder (p:=2*r) (by omega)
    (spectralWeight (Q:=Q) N) (fun i k => ‖transform (P i) (Y i) k‖)
    (fun i => energy N r (P i) (Y i)) (spectral_nonneg N)
    (fun i k => norm_nonneg _) (fun i => energy_nonneg _ _ (hp i) _)
    (fun i => moment_bound hN hQ r (hp i) (Y i))
  calc
    _ ≤ 2*∑ v, tupleWeight P v*tent N (tupleSum Y v-c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro v _
      rw [mul_left_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (tent_majorant hN b (tupleSum Y v))
        (Finset.prod_nonneg fun i _ => hp i (v i))
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mean_tent_bound hN P Y c).trans hh) (by norm_num)

end IntervalMoment
end Hailstone
end

/-! # 22 · Spacing.lean -/

/-!
# Separation of admissible integer differences, §5, Lemma 6
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.

This module makes explicit the external number-theoretic input. The
hypothesis TwoForms is the finite-lines consequence of the p-adic
Subspace Theorem used in the manuscript. No declaration of that
theorem is introduced as an axiom.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone
namespace Spacing

/-- Any finite set of real ratios different from 1 has a positive
    minimum distance from 1. The same bound then works for all its lines. -/
lemma finite_angles (E : Finset ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ r ∈ E, r ≠ 1 → d ≤ |1-r| := by
  induction E using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert a E ha ih =>
    obtain ⟨d,hd,he⟩ := ih
    by_cases h : a = 1
    · refine ⟨d,hd,?_⟩
      intro r hr hn
      rcases Finset.mem_insert.mp hr with heq|he'
      · exact False.elim (hn (heq.trans h))
      · exact he r he' hn
    · refine ⟨min d |1-a|,lt_min hd (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h))),?_⟩
      intro r hr hn
      rcases Finset.mem_insert.mp hr with heq|he'
      · rw [heq]; exact min_le_right _ _
      · exact (min_le_left _ _).trans (he r he' hn)

def Supported (S : Finset ℕ) (g : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ g → p ∈ S

/-- A specialized external input: the two forms at infinity are
    (Y-Z,Z), and the forms at the allowed finite places are (Y,Z).
    Factors of 2, 3 and the primes in S are allowed. The denominator
    2^M g 3^b has been cleared in the product bound. The real slopes
    of the finitely many exceptional lines are collected in E. -/
def TwoForms : Prop :=
  ∀ S : Finset ℕ, ∀ A ε : ℝ, 0 < A → 0 < ε →
    ∃ E : Finset ℝ, ∀ᶠ L : ℕ in atTop, ∀ M b g : ℕ, 0 < g → Supported S g →
      ∀ Y Z₀ : ℤ, Y ≠ 0 → Z₀ ≠ 0 → Y ≠ Z₀ →
        (2:ℤ)^M ∣ Y → (g:ℤ)*3^b ∣ Z₀ →
        |(Y:ℝ)| ≤ two (A*L) → |(Z₀:ℝ)| ≤ two (A*L) →
        |(Y:ℝ)-Z₀|*|(Z₀:ℝ)| ≤ two (-ε*L)*two M*((g:ℝ)*3^b) →
        (Z₀:ℝ)/(Y:ℝ) ∈ E

/-- Eliminate the finitely many slopes by the ratio argument. -/
lemma lines_give_gap (hST : TwoForms) (S : Finset ℕ) {A ε : ℝ}
    (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ M b g : ℕ, 0 < g → Supported S g →
      ∀ Y Z₀ : ℤ, Y ≠ 0 → Z₀ ≠ 0 → Y ≠ Z₀ →
        (2:ℤ)^M ∣ Y → (g:ℤ)*3^b ∣ Z₀ →
        |(Y:ℝ)| ≤ two (A*L) → |(Z₀:ℝ)| ≤ two (A*L) →
        |(Y:ℝ)-Z₀|*|(Z₀:ℝ)| ≤ two (-ε*L)*two M*((g:ℝ)*3^b) →
        two (-ε*L)*|(Y:ℝ)| ≤ |(Y:ℝ)-Z₀| := by
  obtain ⟨E,hE⟩ := hST S A ε hA hε
  obtain ⟨d,hd,hang⟩ := finite_angles E
  filter_upwards [hE,(two_tends_zero hε).eventually (gt_mem_nhds hd)]
    with L hL hsmall
  intro M b g hg hs Y Z₀ hy hz hne hY hZ hhy hhz hprod
  have hr := hL M b g hg hs Y Z₀ hy hz hne hY hZ hhy hhz hprod
  have hy' : (Y:ℝ) ≠ 0 := by exact_mod_cast hy
  have h₀ : (Z₀:ℝ)/(Y:ℝ) ≠ 1 := by
    intro h
    have he := (div_eq_one_iff_eq hy').mp h
    exact hne (by exact_mod_cast he.symm)
  have h₁ := hsmall.le.trans (hang _ hr h₀)
  have hid : 1-(Z₀:ℝ)/(Y:ℝ) = ((Y:ℝ)-Z₀)/(Y:ℝ) := by
    rw [sub_div, div_self hy']
  rw [hid,abs_div] at h₁
  exact (le_div_iff₀ (abs_pos.mpr hy')).mp h₁

lemma cancel_odd {a c : ℤ} (ha : Odd a) {u : ℕ}
    (h : (2:ℤ)^u ∣ a*c) : (2:ℤ)^u ∣ c := by
  induction u generalizing c with
  | zero => simp
  | succ u ih =>
    rw [pow_succ'] at h
    have he : Even (a*c) := even_iff_two_dvd.mpr (dvd_trans (dvd_mul_right _ _) h)
    have ec := (Int.even_mul.mp he).resolve_left (Int.not_even_iff_odd.mpr ha)
    obtain ⟨v,hv⟩ := even_iff_two_dvd.mp ec
    rw [hv,mul_left_comm a] at h
    rw [hv,pow_succ']
    exact mul_dvd_mul_left 2 (ih ((Int.mul_dvd_mul_iff_left (by norm_num : (2:ℤ) ≠ 0)).mp h))

/-- Denominator-cleared form of the distance test for a signed
    B-difference, with M = n_tot-u. -/
def Near (L u M b g : ℕ) (d : ℤ) : Prop :=
  ∃ w : ℤ, |(w:ℝ)| < two L ∧ (2:ℤ)^(u+M) ∣ (2:ℤ)^u*d + (g:ℤ)*3^b*w

lemma near_lift {L u M b g : ℕ} {d : ℤ} (hg : Odd (g:ℤ)) (hd : Near L u M b g d) :
    ∃ a c : ℤ, d = (2:ℤ)^M*a - (g:ℤ)*3^b*c ∧ |(c:ℝ)| ≤ two ((L:ℝ)-u) := by
  obtain ⟨w,hw,hdiv⟩ := hd
  rw [pow_add] at hdiv
  have hs : (2:ℤ)^u ∣ (g:ℤ)*3^b*w := by
    have hh := dvd_trans (dvd_mul_right _ _) hdiv
    have hd' := Int.dvd_sub hh (dvd_mul_right ((2:ℤ)^u) d)
    simpa only [add_sub_cancel_left] using hd'
  have hodd := hg.mul (show Odd ((3:ℤ)^b) from (show Odd (3:ℤ) by exact ⟨1,rfl⟩).pow)
  obtain ⟨c,hc⟩ := cancel_odd hodd hs
  rw [hc,mul_left_comm ((g:ℤ)*3^b),← mul_add] at hdiv
  have he := (Int.mul_dvd_mul_iff_left (show (2:ℤ)^u ≠ 0 by positivity)).mp hdiv
  obtain ⟨a,ha⟩ := he
  refine ⟨a,c,by linarith,?_⟩
  rw [hc] at hw
  push_cast at hw
  rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^u)] at hw
  rw [two_sub,two_nat u,le_div_iff₀ (by positivity),mul_comm]
  exact hw.le

lemma lift_gap {L u M b g : ℕ} {d e : ℤ} (hg : Odd (g:ℤ))
    (hd : Near L u M b g d) (he : Near L u M b g e) :
    ∃ Y Z₀ : ℤ, d-e = Y-Z₀ ∧ (2:ℤ)^M ∣ Y ∧ (g:ℤ)*3^b ∣ Z₀ ∧
      |(Z₀:ℝ)| ≤ ((g:ℝ)*3^b)*two ((L:ℝ)-u+1) := by
  obtain ⟨a,c,ha,hc⟩ := near_lift hg hd
  obtain ⟨a',c',ha',hc'⟩ := near_lift hg he
  refine ⟨(2:ℤ)^M*(a-a'),(g:ℤ)*3^b*(c-c'),by rw [ha,ha'];ring,
    dvd_mul_right _ _,dvd_mul_right _ _,?_⟩
  push_cast
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (g:ℝ)*3^b by positivity),two_add,two_one]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hc
  obtain ⟨h₃,h₄⟩ := abs_le.mp hc'
  apply abs_le.mpr
  constructor <;> linarith

lemma multiple_size {Y d : ℤ} (hy : Y ≠ 0) (hd : 0 < d) (h : d ∣ Y) :
    (d:ℝ) ≤ |(Y:ℝ)| := by
  obtain ⟨a,ha⟩ := h
  have hn : a ≠ 0 := by intro e; rw [e,mul_zero] at ha; exact hy ha
  have h₁ : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [ha,Int.cast_mul,abs_mul,abs_of_pos hp]
  exact le_mul_of_one_le_right hp.le h₁

lemma height_three (b : ℕ) : two (theta*(b:ℝ)) = (3:ℝ)^b := by
  rw [mul_comm,two_mul_nat,show two theta = 3 by
    rw [two,theta_log, Real.exp_log (by norm_num)]]

lemma height_gap {L : ℕ} {A : ℝ} {Y Z₀ : ℤ} (hL : 1 ≤ L)
    (hZ : |(Z₀:ℝ)| ≤ two (A*L)*two ((L:ℝ)+1))
    (hd : |(Y:ℝ)-Z₀| ≤ two (A*L)) :
    |(Y:ℝ)| ≤ two ((A+3)*L) ∧ |(Z₀:ℝ)| ≤ two ((A+3)*L) := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have h₀ : 1 ≤ two ((L:ℝ)+1) := by rw [← two_zero];exact two_mono (by positivity)
  have h₁ : two (A*L) ≤ two (A*L)*two ((L:ℝ)+1) :=
    le_mul_of_one_le_right (two_pos _).le h₀
  have h₂ : 2*(two (A*L)*two ((L:ℝ)+1)) ≤ two ((A+3)*L) := by
    rw [← two_one,← two_add,← two_add]
    exact two_mono (by linarith)
  have h₃ : |(Y:ℝ)| ≤ |(Y:ℝ)-Z₀| + |(Z₀:ℝ)| := by
    simpa only [sub_add_cancel] using abs_add_le ((Y:ℝ)-Z₀) (Z₀:ℝ)
  exact ⟨by linarith,by linarith [two_pos (A*L)]⟩

/-- Uniform separation for fixed height exponent A. The bound on
    g 3^b follows from the size assumptions on g and the bit length. -/
theorem separation (hST : TwoForms) (S : Finset ℕ) {A ε : ℝ}
    (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ u M b g : ℕ, ∀ D₀ : ℝ, 0 < g → Odd (g:ℤ) →
      Supported S g → (g:ℝ)*3^b ≤ two (A*L) →
      D₀ ≤ (u:ℝ)+M-L → D₀ ≤ M → D₀ ≤ theta*b →
      ∀ d e : ℤ, Near L u M b g d → Near L u M b g e → d ≠ e →
        two (D₀-ε*L) ≤ |(d:ℝ)-e| := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/ε)
  filter_upwards [lines_give_gap hST S (show 0 < A+3 by linarith)
    (show 0 < ε/2 by positivity),eventually_ge_atTop (n+1)] with L hlines hL
  intro u M b g D₀ hg hg' hs hheight hD hM hb d e hd he hne
  obtain ⟨Y,Z₀,heq,hY,hZ,hc⟩ := lift_gap hg' hd he
  have he' : (d:ℝ)-e = (Y:ℝ)-Z₀ := by exact_mod_cast heq
  rw [he']
  have hn' : Y ≠ Z₀ := fun h => hne (sub_eq_zero.mp (heq.trans (sub_eq_zero.mpr h)))
  have hpos : 0 < (g:ℝ) := by exact_mod_cast hg
  let B₀ := (g:ℝ)*3^b
  have hbp : 0 < B₀ := by unfold B₀; positivity
  have h₁ : two D₀ ≤ B₀ := by
    have h3 := two_mono hb
    rw [height_three] at h3
    exact h3.trans (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast (show 1 ≤ g by omega)))
  have h₂ : two D₀ ≤ two M := two_mono hM
  have h₃ : two (D₀-ε*L) ≤ two D₀ := two_mono (sub_le_self _ (by positivity))
  have hySize (hy : Y ≠ 0) : two M ≤ |(Y:ℝ)| := by
    rw [two_nat]
    have h := multiple_size hy (show 0 < (2:ℤ)^M by positivity) hY
    push_cast at h
    exact h
  by_cases hy : Y = 0
  · have hz : Z₀ ≠ 0 := fun h => hn' (hy.trans h.symm)
    have h := multiple_size hz (show 0 < (g:ℤ)*3^b by positivity) hZ
    push_cast at h
    rw [hy,Int.cast_zero,zero_sub,abs_neg]
    exact h₃.trans (h₁.trans h)
  by_cases hz : Z₀ = 0
  · rw [hz,Int.cast_zero,sub_zero]
    exact h₃.trans (h₂.trans (hySize hy))
  by_contra! hsmall
  have hL' : (n:ℝ) ≤ L := by exact_mod_cast (show n ≤ L by omega)
  have hbig := (div_lt_iff₀ hε).mp (hn.trans_le hL')
  have hc' : |(Z₀:ℝ)| ≤ two (A*L)*two ((L:ℝ)+1) :=
    hc.trans (mul_le_mul hheight (two_mono (by linarith
      [(Nat.cast_nonneg u : 0 ≤ (u:ℝ))])) (two_pos _).le (two_pos _).le)
  have hbound := height_gap (Y:=Y) (Z₀:=Z₀) (A:=A) (by omega : 1 ≤ L) hc'
    (hsmall.le.trans (h₃.trans (h₁.trans hheight)))
  have hprod : |(Y:ℝ)-Z₀|*|(Z₀:ℝ)| ≤ two (-(ε/2)*L)*two M*B₀ := by
    calc
      _ ≤ two (D₀-ε*L)*(B₀*two ((L:ℝ)-u+1)) :=
        mul_le_mul hsmall.le hc (abs_nonneg _) (two_pos _).le
      _ = two (D₀-ε*L+((L:ℝ)-u+1))*B₀ := by rw [two_add (D₀-ε*L)];ring
      _ ≤ two (-(ε/2)*L+(M:ℝ))*B₀ :=
        mul_le_mul_of_nonneg_right (two_mono (by linarith)) hbp.le
      _ = _ := by rw [two_add]
  have hfinal := hlines M b g hg hs Y Z₀ hy hz hn' hY hZ hbound.1 hbound.2 hprod
  have hle : two (D₀-ε*L) ≤ two (-(ε/2)*L)*|(Y:ℝ)| := by
    rw [sub_eq_add_neg,two_add,← neg_mul,mul_comm (two D₀)]
    exact mul_le_mul (two_mono (by linarith)) (h₂.trans (hySize hy))
      (two_pos _).le (two_pos _).le
  exact (not_lt_of_ge (hle.trans hfinal)) hsmall

/-! ## From a gap to a bound on the number of possible integer differences -/

lemma packing (E : Finset ℤ) {B₀ Δ : ℝ} (hb : 0 ≤ B₀) (hd : 0 < Δ)
    (hsize : ∀ x ∈ E, |(x:ℝ)| ≤ B₀)
    (hgap : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → Δ ≤ |(x:ℝ)-y|) :
    (E.card:ℝ) ≤ 2*B₀/Δ+1 := by
  let score (x : ℤ) := ((x:ℝ)+B₀)/Δ
  let index (x : ℤ) := ⌊score x⌋₊
  let n := ⌊2*B₀/Δ⌋₊
  have hlo (x : ℤ) (hx : x ∈ E) : (index x:ℝ) ≤ score x := by
    apply Nat.floor_le
    exact div_nonneg (by linarith [(abs_le.mp (hsize x hx)).1]) hd.le
  have hhi (x : ℤ) : score x < (index x:ℝ)+1 := Nat.lt_floor_add_one _
  have hmap : Set.MapsTo index (↑E : Set ℤ) (↑(Finset.range (n+1)) : Set ℕ) := by
    intro x hx
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    exact Nat.le_floor ((hlo x hx).trans (div_le_div_of_nonneg_right
      (by linarith [(abs_le.mp (hsize x hx)).2]) hd.le))
  have hinj : Set.InjOn index (↑E : Set ℤ) := by
    intro x hx y hy hxy
    by_contra hne
    have h₁ := hlo x hx
    have h₂ := hlo y hy
    have h₃ := hhi x
    have h₄ := hhi y
    rw [hxy] at h₁ h₃
    have he : |(x:ℝ)-y| < Δ := by
      unfold score at h₁ h₂ h₃ h₄
      have a := (le_div_iff₀ hd).mp h₁
      have b := (le_div_iff₀ hd).mp h₂
      have c := (div_lt_iff₀ hd).mp h₃
      have d := (div_lt_iff₀ hd).mp h₄
      apply abs_lt.mpr
      constructor <;> linarith
    exact (not_lt_of_ge (hgap x hx y hy hne)) he
  have hh := Finset.card_le_card_of_injOn index hmap hinj
  rw [Finset.card_range] at hh
  have hh' : (E.card:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hh
  exact hh'.trans (add_le_add (Nat.floor_le (by positivity)) le_rfl)

/-- Lemma 6 conditional on the finite-lines input. H bounds the atom
    size up to a factor C(1+L). Absorb that factor into εL at the end. -/
theorem lemma_six_of_two_forms (hST : TwoForms) (S : Finset ℕ)
    {A C ε : ℝ} (hA : 0 < A) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ u M b g : ℕ, ∀ D₀ H : ℝ, 0 < g → Odd (g:ℤ) →
      Supported S g → (g:ℝ)*3^b ≤ two (A*L) →
      D₀ ≤ (u:ℝ)+M-L → D₀ ≤ M → D₀ ≤ theta*b → D₀ ≤ H →
      ∀ E : Finset ℤ, (∀ d ∈ E, Near L u M b g d ∧ |(d:ℝ)| ≤ C*(1+L)*two H) →
      (E.card:ℝ) ≤ two (H-D₀+ε*L) := by
  have hc : 0 < ε/4 := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (2*C+1)
  filter_upwards [separation hST S hA (show 0 < ε/2 by positivity),
    absorb_linear hc,eventually_ge_atTop n] with L sep hlin hL
  intro u M b g D₀ H hg hodd hsup hheight hD hM hb hH E hE
  let d := two (D₀-ε/2*L)
  let B₀ := C*(1+(L:ℝ))*two H
  have hd : 0 < d := two_pos _
  have hB : 0 < B₀ := mul_pos (by positivity) (two_pos _)
  have hgap : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → d ≤ |(x:ℝ)-y| :=
    fun x hx y hy hne => sep u M b g D₀ hg hodd hsup hheight hD hM hb x y
      (hE x hx).1 (hE y hy).1 hne
  refine (packing E hB.le hd (fun x hx => (hE x hx).2) hgap).trans ?_
  let K := H-D₀+ε/2*L
  have hk : 0 ≤ K := add_nonneg (sub_nonneg.mpr hH) (by positivity)
  have h1 : 1 ≤ two K := by rw [← two_zero]; exact two_mono hk
  have h₂ : 2*B₀/d = 2*C*(1+(L:ℝ))*two K := by
    have he : two H/d = two K := by
      unfold d K
      rw [← two_sub]
      congr 1
      ring
    rw [← he]
    unfold B₀
    ring
  have h₃ : 2*C*(1+(L:ℝ))+1 ≤ two (ε/2*L) := by
    have hC' : 2*C+1 ≤ two (ε/4*L) :=
      hn.le.trans ((show (n:ℝ) ≤ (L:ℝ)+1 by
        exact_mod_cast (show n ≤ L+1 by omega)).trans hlin)
    have he : two (ε/2*L) = two (ε/4*L)*two (ε/4*L) := by
      rw [← two_add]
      congr 1
      ring
    rw [he]
    have h := mul_le_mul hC' hlin (by positivity) (two_pos _).le
    linarith [(Nat.cast_nonneg L : 0 ≤ (L:ℝ))]
  rw [h₂]
  calc
    _ ≤ (2*C*(1+(L:ℝ))+1)*two K := by linarith
    _ ≤ two (ε/2*L)*two K := mul_le_mul_of_nonneg_right h₃ (two_pos _).le
    _ = _ := by rw [← two_add]; congr 1; unfold K; ring

end Spacing
end Hailstone
end

/-! # 23 · ClusterTails.lean -/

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

/-! # 24 · Normal.lean -/

/-!
# The last MGF argument in §20 (Theorem 23)
Uncompiled proof draft. NormalTaylor and NearOneTransfer are explicit
inputs. The conclusion here is the MGF limit, prior to applying a
continuity theorem for probability laws.
-/
noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

/-- F(s) from the optimization over z = exp y in (0,1). -/
def normalProfile (m : ℕ) (s : ℝ) : ℝ :=
  sInf ((fun z : ℝ =>
    (Real.log (partitionZ m (Real.exp s) z)-theta*Real.log (2*z))/(1+theta))
    '' Set.Ioo 0 1)

def NormalTaylor : Prop :=
  ∃ η C₀ : ℝ, 0 < η ∧ 0 < C₀ ∧ ∀ m : ℕ, 2 ≤ m → ∀ s : ℝ, |s| ≤ η →
    |normalProfile m s - normalProfile m 0 -
      q^m/(1+theta)*s - clusterVariance m*s^2/2| ≤ C₀*q^m*|s|^3

def NearOneTransfer (a t m : ℕ → ℕ) : Prop :=
  ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) →
    Tendsto (fun X => survivorPGF (a X) X (t X) (m X) (Real.exp (s X)) /
      Real.exp ((t X:ℝ)*(normalProfile (m X) (s X)-normalProfile (m X) 0))) atTop (𝓝 1)

def standardizedMGF (a X t m : ℕ) (b : ℝ) :=
  (∑ x ∈ survivors a X t,
    Real.exp (b*(((clusters m t x:ℝ)-intensity t m)/Real.sqrt ((t:ℝ)*clusterVariance m)))) /
      (survivors a X t).card

lemma centered_formula (a X t m : ℕ) (b : ℝ) :
    let s := b/Real.sqrt ((t:ℝ)*clusterVariance m)
    standardizedMGF a X t m b =
      survivorPGF a X t m (Real.exp s) * Real.exp (-s*intensity t m) := by
  let v := Real.sqrt ((t:ℝ)*clusterVariance m)
  let s := b/v
  have he (x : ℕ) : Real.exp (b*(((clusters m t x:ℝ)-intensity t m)/v)) =
      (Real.exp s)^clusters m t x * Real.exp (-s*intensity t m) := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    unfold s
    ring
  change (∑ x ∈ survivors a X t, Real.exp (b*(((clusters m t x:ℝ)-intensity t m)/v))) /
    (survivors a X t).card = survivorPGF a X t m (Real.exp s) * Real.exp (-s*intensity t m)
  simp only [he, ← Finset.sum_mul, survivorPGF,weightedCount,div_mul_eq_mul_div]

lemma standard_scale_zero {t m : ℕ → ℕ} (hm : ∀ᶠ X in atTop, 2 ≤ m X)
    (hg : Tendsto (fun X => intensity (t X) (m X)) atTop atTop) (b : ℝ) :
    Tendsto (fun X => b / Real.sqrt ((t X:ℝ)*clusterVariance (m X))) atTop (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop ?_
  refine tendsto_atTop.2 ?_
  intro c
  filter_upwards [(growing_variance hm hg).eventually (eventually_ge_atTop (c^2))]
    with X hX
  exact Real.le_sqrt_of_sq_le hX

lemma profile_scaled {t m : ℕ → ℕ} (hm : ∀ᶠ X in atTop, 2 ≤ m X)
    (hg : Tendsto (fun X => intensity (t X) (m X)) atTop atTop)
    (hTaylor : NormalTaylor) (b : ℝ) :
    let s := fun X => b / Real.sqrt ((t X:ℝ)*clusterVariance (m X))
    Tendsto (fun X => (t X:ℝ)*(normalProfile (m X) (s X) - normalProfile (m X) 0) -
      s X*intensity (t X) (m X)) atTop (𝓝 (b^2/2)) := by
  let V := fun X => (t X:ℝ)*clusterVariance (m X)
  let s := fun X => b / Real.sqrt (V X)
  have hv : Tendsto V atTop atTop := growing_variance hm hg
  have hs : Tendsto s atTop (𝓝 0) := standard_scale_zero hm hg b
  obtain ⟨η,C₀,hη,hC,he⟩ := hTaylor
  have hl := (scaled_cubic b hm hg).const_mul C₀
  rw [mul_zero] at hl
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hm,hv.eventually_gt_atTop 0,Metric.tendsto_nhds.mp hs η hη,
    hl.eventually (gt_mem_nhds hδ)] with X hX hpos hsmall htail
  rw [Real.dist_eq,sub_zero] at hsmall
  have ht := he (m X) hX (s X) hsmall.le
  have hid : (V X)*(s X)^2 = b^2 := by
    dsimp only [s]
    rw [div_pow,Real.sq_sqrt hpos.le]
    field_simp <;> ring
  have hid' : (t X:ℝ)*clusterVariance (m X)*(s X)^2 = b^2 := hid
  have heq : (t X:ℝ)*(normalProfile (m X) (s X) - normalProfile (m X) 0) -
      s X*intensity (t X) (m X) - b^2/2 =
      (t X:ℝ)*(normalProfile (m X) (s X) - normalProfile (m X) 0 -
        q^(m X)/(1+theta)*s X - clusterVariance (m X)*(s X)^2/2) := by
    rw [intensity,← hid']
    ring
  rw [Real.dist_eq]
  change |(t X:ℝ)*(normalProfile (m X) (s X) - normalProfile (m X) 0) -
      s X*intensity (t X) (m X) - b^2/2| < δ
  rw [heq,abs_mul,abs_of_nonneg (Nat.cast_nonneg (t X) : 0 ≤ (t X:ℝ))]
  refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans_lt ?_
  change C₀*((t X:ℝ)*q^(m X)*|s X|^3) < δ at htail
  linarith

theorem normal_mgf_of_inputs {a t m : ℕ → ℕ}
    (hm : ∀ᶠ X in atTop, 2 ≤ m X)
    (hg : Tendsto (fun X => intensity (t X) (m X)) atTop atTop)
    (hTaylor : NormalTaylor) (hTransfer : NearOneTransfer a t m) (b : ℝ) :
    Tendsto (fun X => standardizedMGF (a X) X (t X) (m X) b)
      atTop (𝓝 (Real.exp (b^2/2))) := by
  let s := fun X => b / Real.sqrt ((t X:ℝ)*clusterVariance (m X))
  have hs : Tendsto s atTop (𝓝 0) := standard_scale_zero hm hg b
  have hp : Tendsto (fun X => (t X:ℝ) *
      (normalProfile (m X) (s X)-normalProfile (m X) 0) - s X*intensity (t X) (m X))
      atTop (𝓝 (b^2/2)) := profile_scaled hm hg hTaylor b
  have hh := (hTransfer s hs).mul hp.rexp
  rw [one_mul] at hh
  refine hh.congr' (Eventually.of_forall fun X => ?_)
  let K := (t X:ℝ)*(normalProfile (m X) (s X)-normalProfile (m X) 0)
  rw [centered_formula]
  change survivorPGF (a X) X (t X) (m X) (Real.exp (s X)) / Real.exp K *
      Real.exp (K - s X*intensity (t X) (m X)) =
      survivorPGF (a X) X (t X) (m X) (Real.exp (s X)) *
      Real.exp (-(s X)*intensity (t X) (m X))
  rw [Real.exp_sub,neg_mul,Real.exp_neg]
  have hK := Real.exp_pos K
  have hL := Real.exp_pos (s X*intensity (t X) (m X))
  field_simp <;> ring

end Hailstone
end
