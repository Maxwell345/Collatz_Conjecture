import Clusters
import CriticalRoot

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
