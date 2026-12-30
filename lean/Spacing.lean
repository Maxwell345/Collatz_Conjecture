import ShortInterval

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
