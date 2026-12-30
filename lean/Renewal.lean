import Orbits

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
