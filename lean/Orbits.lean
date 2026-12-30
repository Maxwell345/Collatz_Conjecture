import Hailstone

/-!
# Logical scope and exact finite cylinders, §§1–3
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

lemma C_pos {x : ℕ} (hx : 0 < x) : 0 < C x := by
  unfold C
  split <;> omega

lemma iterate_pos {x : ℕ} (hx : 0 < x) (n : ℕ) : 0 < C^[n] x := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact C_pos ih

def ReachesOne (x : ℕ) : Prop := ∃ j : ℕ, C^[j] x = 1

/-- The observation about a hypothetical least counterexample at the start of §1. -/
theorem least_counterexample {x : ℕ} (hx : 0 < x) (hn : ¬ ReachesOne x)
    (hmin : ∀ y, 0 < y → y < x → ReachesOne y) (t : ℕ) : NoDrop t x := by
  intro j _
  by_contra! h
  obtain ⟨i,hi⟩ := hmin _ (iterate_pos hx j) h
  exact hn ⟨i+j,by rw [Function.iterate_add_apply,hi]⟩

lemma hit_pullback {k t x d : ℕ} (h : Hit k t (C^[d] x)) : Hit k (t+d) x := by
  obtain ⟨i,hi,hd⟩ := h
  exact ⟨i+d,by omega,by rw [Function.iterate_add_apply]; exact hd⟩

/-- A finite form of the x+1 argument. An odd orbit avoiding multiples
    of 4 for 2n ordinary operations stays in the one-halving branch. -/
lemma avoid_four_affine {x n : ℕ} (hx : bit x = true) (hn : ¬ Hit 2 (2*n) x) :
    2^n * (T^[n] x + 1) = 3^n * (x+1) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h₁ := (when_one hx).2.1
    have h₂ := (when_one hx).2.2
    have hnot : ¬ (2^2 ∣ C x) := fun h => hn ⟨1,by omega,h⟩
    have hy : bit (T x) = true := by
      have hm : T x % 2 ≠ 0 := by
        intro hm
        apply hnot
        change 4 ∣ C x
        omega
      simp [bit,hm]
    have he : C^[2] x = T x := by
      have h := clocks x
      rw [hx] at h
      exact h
    have hs : ¬ Hit 2 (2*n) (T x) := by
      intro h
      rw [← he] at h
      apply hn
      rw [Nat.mul_succ]
      exact hit_pullback h
    have hadd : 2 * (T x + 1) = 3 * (x+1) := by omega
    rw [Function.iterate_succ_apply, pow_succ, pow_succ]
    calc
      _ = 2 * (2^n * (T^[n] (T x)+1)) := by ring
      _ = 2 * (3^n * (T x+1)) := by rw [ih hy hs]
      _ = 3^n * (2 * (T x + 1)) := by ring
      _ = _ := by rw [hadd]; ring

lemma avoid_four_dvd {x n : ℕ} (hx : bit x = true) (hn : ¬ Hit 2 (2*n) x) :
    2^n ∣ x+1 := by
  have hc : Nat.Coprime (2^n) (3^n) := (show Nat.Coprime 2 3 by decide).pow _ _
  apply hc.dvd_of_dvd_mul_left
  rw [← avoid_four_affine hx hn]
  exact dvd_mul_right _ _

lemma odd_hits_four {x : ℕ} (hx : bit x = true) : Hit 2 (2*(x+1)) x := by
  by_contra h
  have hl := Nat.le_of_dvd (Nat.succ_pos x) (avoid_four_dvd hx h)
  exact (Nat.not_lt_of_ge hl) Nat.lt_two_pow_self

/-- The elementary statement in the scope paragraph following Theorem 3. -/
theorem hits_four (x : ℕ) (_hx : 0 < x) : ∃ j : ℕ, 4 ∣ C^[j] x := by
  by_cases h : 4 ∣ x
  · exact ⟨0,h⟩
  cases hb : bit x with
  | true =>
    obtain ⟨j,_,hj⟩ := odd_hits_four hb
    exact ⟨j,hj⟩
  | false =>
    have he : 2 * C x = x := by rw [(when_zero hb).2.2,(when_zero hb).2.1]
    have hy : bit (C x) = true := by
      have hm : C x % 2 ≠ 0 := by omega
      simp [bit,hm]
    obtain ⟨j,_,hj⟩ := odd_hits_four hy
    exact ⟨j+1,by rw [Function.iterate_succ_apply]; exact hj⟩

lemma cycle_one (j : ℕ) : C^[j] 1 = 1 ∨ C^[j] 1 = 4 ∨ C^[j] 1 = 2 := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h|h|h <;> rw [h] <;> decide

theorem cycle_avoids_eight (j : ℕ) : ¬ (8 ∣ C^[j] 1) := by
  rcases cycle_one j with h|h|h <;> rw [h] <;> decide

/-- The convention in §§2–3 is H_k ≥ t, as opposed to H_k > t in (4). -/
def Waiting (k t x : ℕ) : Prop := ∀ j : ℕ, j < t → ¬ (2^k ∣ C^[j] x)
def waitingSet (a X t k : ℕ) : Finset ℕ := (interval a X).filter (Waiting k t)
def B (a X t k : ℕ) : ℕ := (waitingSet a X t k).card

lemma waiting_succ_iff (k t x : ℕ) : Waiting k (t+1) x ↔ ¬ Hit k t x := by
  constructor
  · rintro h ⟨j,hj,hd⟩
    exact h j (by omega) hd
  · intro h j hj hd
    exact h ⟨j,by omega,hd⟩

lemma waiting_mono {k k' t x : ℕ} (h : k ≤ k') (hw : Waiting k t x) :
    Waiting k' t x := by
  intro j hj hd
  exact hw j hj (dvd_trans (Nat.pow_dvd_pow 2 h) hd)

lemma waiting_subset (a X t : ℕ) {k k' : ℕ} (h : k ≤ k') :
    waitingSet a X t k ⊆ waitingSet a X t k' := by
  intro x hx
  obtain ⟨hx,hw⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx,waiting_mono h hw⟩

lemma waiting_and_surviving (a X t k : ℕ) :
    waitingSet a X (t+1) k ∩ survivors a X t = misses a X t k := by
  ext x
  simp only [waitingSet, survivors, misses, Finset.mem_inter, Finset.mem_filter,
    waiting_succ_iff]
  tauto

/-! ## Equation (14), with the invertible factor 3^K left on the left -/

def leadingZeros (h : ℕ) := List.replicate h false
def cylinderCode (h : ℕ) (w : Word) := (leadingZeros h ++ w) ++ [true]

@[simp] lemma leading_length (h : ℕ) : (leadingZeros h).length = h := by simp [leadingZeros]
@[simp] lemma leading_ones (h : ℕ) : ones (leadingZeros h) = 0 := by
  simp [leadingZeros,ones,List.count_replicate]

@[simp] lemma cylinder_length (h : ℕ) (w : Word) :
    (cylinderCode h w).length = h + w.length + 1 := by simp [cylinderCode]

lemma leading_offset (h : ℕ) (w : Word) :
    offset (leadingZeros h ++ w) = 2^h * offset w := by
  induction h with
  | zero => simp [leadingZeros]
  | succ h ih =>
    rw [show leadingZeros (h+1) = false::leadingZeros h from List.replicate_succ,
      List.cons_append, offset, ih, pow_succ']
    simp [mul_assoc]

lemma odd_modEq_one {x : ℕ} (hb : bit x = true) : x ≡ 1 [MOD 2] := by
  have h := (when_one hb).1
  change x % 2 = 1 % 2
  omega

lemma right_end {x : ℕ} {u : Word}
    (hu : bits (u.length+1) x = u ++ [true]) :
    bits u.length x = u ∧ bit (T^[u.length] x) = true := by
  have e : bits (u++[true]).length x = u++[true] := by
    simpa only [List.length_append,List.length_singleton] using hu
  obtain ⟨hp,he⟩ := bits_split e
  exact ⟨hp, by simpa [bits] using he⟩

lemma residue_forward {x h : ℕ} {w : Word}
    (hw : bits (h+w.length+1) x = cylinderCode h w) :
    3^ones w * x + 2^h * offset w ≡ 2^(h+w.length) [MOD 2^(h+w.length+1)] := by
  let u := leadingZeros h ++ w
  have hl : u.length = h+w.length := by simp [u]
  have he : bits (u.length+1) x = u++[true] := by rw [hl]; exact hw
  obtain ⟨hp,hb⟩ := right_end he
  have hm := (odd_modEq_one hb).mul_left' (2^u.length)
  rw [affine, hp, mul_one, ← pow_succ, hl] at hm
  have ho : ones u = ones w := by simp [u]
  have hf : offset u = 2^h * offset w := leading_offset _ _
  rw [ho,hf] at hm
  exact hm

/-- Equivalent to the paper's congruence after multiplying by 3^K.
    The last true bit imposes the odd endpoint and gives the extra +1. -/
theorem paper_eq_fourteen (x h : ℕ) (w : Word) :
    bits (h+w.length+1) x = cylinderCode h w ↔
      3^ones w * x + 2^h * offset w ≡ 2^(h+w.length) [MOD 2^(h+w.length+1)] := by
  refine ⟨residue_forward, ?_⟩
  intro hx
  let n := h+w.length+1
  have hw : cylinderCode h w ∈ (interval 0 (2^n)).image (bits n) := by
    rw [period_image]
    exact mem_words.mpr (cylinder_length h w)
  obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hw
  have hy' := residue_forward (x:=y) (h:=h) (w:=w) hy
  have hc : Nat.Coprime (2^n) (3^ones w) := (show Nat.Coprime 2 3 by decide).pow _ _
  have hxy : x ≡ y [MOD 2^n] :=
    Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_right_cancel' _ (hx.trans hy'.symm))
  exact (bits_of_modEq hxy).trans hy

lemma fiber_discrepancy (a X n : ℕ) {w : Word} (hw : w.length=n) :
    |((fiber a X n w).card:ℝ) - (X:ℝ)/(2:ℝ)^n| ≤ 1 := by
  let d : ℕ := 2^n
  have hd : 0 < d := by unfold d; positivity
  have hu := (fiber_bounds a X n hw).1
  have hc : X/d ≤ (fiber a X n w).card := by
    have h := Finset.card_le_card (fiber_mono a n w (Nat.mul_div_le X d))
    change (fiber a (2^n*(X/d)) n w).card ≤ _ at h
    rw [fiber_multiple _ _ _ hw] at h
    exact h
  have hl : X ≤ 2^n*(fiber a X n w).card + 2^n := by
    have hp := Nat.lt_mul_div_succ X hd
    have hh := Nat.mul_le_mul_left d hc
    rw [Nat.mul_succ] at hp
    change X ≤ d*(fiber a X n w).card + d
    omega
  have h₁ : (2:ℝ)^n*(fiber a X n w).card ≤ (X:ℝ)+2^n := by exact_mod_cast hu
  have h₂ : (X:ℝ) ≤ (2:ℝ)^n*(fiber a X n w).card+2^n := by exact_mod_cast hl
  have hpos : 0 < (2:ℝ)^n := by positivity
  apply abs_le.mpr
  constructor
  · have h : (X:ℝ)/(2:ℝ)^n ≤ (fiber a X n w).card + (1:ℝ) :=
      (div_le_iff₀ hpos).mpr (by linarith)
    linarith
  · have h : ((fiber a X n w).card:ℝ)-1 ≤ (X:ℝ)/(2:ℝ)^n :=
      (le_div_iff₀ hpos).mpr (by linarith)
    linarith

theorem cylinder_discrepancy (a X h : ℕ) (w : Word) :
    |((fiber a X (h+w.length+1) (cylinderCode h w)).card:ℝ) -
      (X:ℝ) / (2:ℝ)^(h+w.length+1)| ≤ 1 :=
  fiber_discrepancy a X _ (cylinder_length h w)

end Hailstone
end
