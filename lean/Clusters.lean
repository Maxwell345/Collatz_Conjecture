import Frequency
import Orbits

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
