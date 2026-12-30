import Mathlib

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
