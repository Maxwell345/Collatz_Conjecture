import CriticalBounds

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
