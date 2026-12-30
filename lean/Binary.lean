import Renewal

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
