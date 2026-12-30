import LinearCount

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
