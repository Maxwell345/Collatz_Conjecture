import Waiting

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
