import FirstNegative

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
