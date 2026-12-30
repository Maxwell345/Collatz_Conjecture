import Terminal

/-!
# Theorem 18, part II: count the linear condition by cylinders.
Lean 4 / mathlib v4.24.0. Uncompiled proof draft.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

def cyl (a X : ℕ) (v : Tiles) (b : ℕ) :=
  fiber a X (withEnd v b).length (withEnd v b)

def terminalCyl (a X t : ℕ) (v : Tiles) := cyl a X v (lastBits t v)

def linearWeight (a X t m : ℕ) (u : ℝ) : ℝ :=
  ∑ x ∈ linearSet a X t, u^clusters m t x

def cylWeight (a X t m : ℕ) (u : ℝ) (v : Tiles) : ℝ :=
  ∑ x ∈ terminalCyl a X t v, u^clusters m t x

def refTerm (m t : ℕ) (u : ℝ) (v : Tiles) :=
  fair v.sum * prefixWeight m u v * endMass m (t-duration v) u

lemma mem_cyl {a X x b : ℕ} {v : Tiles} :
    x ∈ cyl a X v b ↔ x ∈ interval a X ∧ Reads (withEnd v b) x := mem_fiber

lemma terminal_info {v : Tiles} {t : ℕ} (hv : v ∈ terminalLists t) :
    Valid v ∧ duration v < t ∧ LinearPositive v t := by
  obtain ⟨h,hd,hp⟩ := (mem_terminalLists _ _).mp hv
  exact ⟨fun b hb => (h b hb).1,hd,hp⟩

lemma mem_terminalCyl {a X x t : ℕ} {v : Tiles} (hv : v ∈ terminalLists t) :
    x ∈ terminalCyl a X t v ↔ x ∈ interval a X ∧ Terminal t v x := by
  obtain ⟨h₁,h₂,_⟩ := terminal_info hv
  rw [terminalCyl,mem_cyl,Terminal, and_iff_right h₁, and_iff_right h₂]

lemma linear_decomp {a t : ℕ} (ha : 0 < a) (ht : 0 < t) (X : ℕ) :
    linearSet a X t = (terminalLists t).biUnion (terminalCyl a X t) := by
  ext x
  rw [linearSet,Finset.mem_filter,Finset.mem_biUnion]
  constructor
  · rintro ⟨hi,hp⟩
    have hx := ha.trans_le (mem_interval.mp hi).1
    obtain ⟨v,hv⟩ := terminal_exists ht hx (linear_odd ht hp)
    have hm : v ∈ terminalLists t := by
      apply (mem_terminalLists _ _).mpr
      refine ⟨?_,hv.2.1,(terminal_positive hx hv).mp hp⟩
      intro b hb
      have h := hv.2.1
      unfold duration at h
      exact ⟨hv.1 b hb,by have := valid_bound hv.1 b hb; omega⟩
    exact ⟨v,hm,(mem_terminalCyl hm).mpr ⟨hi,hv⟩⟩
  · rintro ⟨v,hv,he⟩
    obtain ⟨hi,hr⟩ := (mem_terminalCyl hv).mp he
    have hx := ha.trans_le (mem_interval.mp hi).1
    exact ⟨hi,(terminal_positive hx hr).mpr (terminal_info hv).2.2⟩

lemma linear_weight_sum {a t : ℕ} (ha : 0 < a) (ht : 0 < t) (X m : ℕ) (u : ℝ) :
    linearWeight a X t m u = ∑ v ∈ terminalLists t, cylWeight a X t m u v := by
  have hd : Set.PairwiseDisjoint (↑(terminalLists t) : Set Tiles) (terminalCyl a X t) := by
    intro v hv w hw hne
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    obtain ⟨hi,hr⟩ := (mem_terminalCyl hv).mp h₁
    exact hne (terminal_unique (ha.trans_le (mem_interval.mp hi).1) hr
      ((mem_terminalCyl hw).mp h₂).2)
  rw [linearWeight, linear_decomp ha ht,Finset.sum_biUnion hd] <;> rfl

lemma cylinder_rounding (a X : ℕ) {v : Tiles} (hv : Valid v) {b : ℕ} (hb : 0 < b) :
    |((cyl a X v b).card:ℝ) - (X:ℝ)*fair v.sum*fair b| ≤ 1 := by
  have hn : (withEnd v b).length = v.sum+b := by
    rw [withEnd,List.length_append,(valid_stats hv).1,needle_len hb]
  have hh := fiber_discrepancy a X _ (w:=withEnd v b) rfl
  change |((cyl a X v b).card:ℝ) - (X:ℝ)/(2:ℝ)^(withEnd v b).length| ≤ 1 at hh
  rw [hn,pow_add] at hh
  have he : (X:ℝ)*fair v.sum*fair b = (X:ℝ)/((2:ℝ)^v.sum*2^b) := by
    unfold fair
    rw [div_pow,div_pow,one_pow,one_pow]
    ring
  rw [he]
  exact hh

lemma long_subset {a t b : ℕ} (ha : 0 < a) (X : ℕ) {v : Tiles}
    (hv : v ∈ terminalLists t) (hb : lastBits t v ≤ b) :
    cyl a X v b ⊆ terminalCyl a X t v := by
  intro x hx
  obtain ⟨hi,hr⟩ := mem_cyl.mp hx
  have hx' := ha.trans_le (mem_interval.mp hi).1
  have hu := (terminal_info hv).1
  obtain ⟨hw,ho,hg⟩ := (reads_end hx' hu ((lastBits_pos _ _).trans_le hb)).mp hr
  exact mem_cyl.mpr ⟨hi,(reads_end hx' hu (lastBits_pos _ _)).mpr ⟨hw,ho,hb.trans hg⟩⟩

/-- If b ≤ m the second cylinder subtracts precisely the final triggers
    at level m+1. No extra factor is charged for the following halvings. -/
lemma cyl_weight_short {a t m : ℕ} (ha : 0 < a) (X : ℕ) {v : Tiles}
    (hv : v ∈ terminalLists t) (hb : lastBits t v ≤ m) (u : ℝ) :
    cylWeight a X t m u v = prefixWeight m u v *
      (((terminalCyl a X t v).card:ℝ) - (1-u)*(cyl a X v (m+1)).card) := by
  let E := terminalCyl a X t v
  let F := cyl a X v (m+1)
  have hsub : F ⊆ E := long_subset ha X hv (by omega)
  have hf : (∑ x ∈ E, if x ∈ F then (1:ℝ) else 0) = (F.card:ℝ) := by
    rw [Finset.sum_boole]
    have he : E.filter (fun x => x ∈ F) = F := by
      ext x
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hsub h,h⟩⟩
    rw [he]
  calc
    _ = ∑ x ∈ E, prefixWeight m u v * (1-(1-u)*(if x ∈ F then 1 else (0:ℝ))) := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      obtain ⟨hi,hr⟩ := (mem_terminalCyl hv).mp hx
      have hx' := ha.trans_le (mem_interval.mp hi).1
      have hlong : x ∈ F ↔ m < gap (lastOdd v x) := by
        rw [show F = cyl a X v (m+1) by rfl,mem_cyl,and_iff_right hi]
        exact terminal_long hx' hr hb
      rw [terminal_weight hx' hr,tileWeight]
      by_cases h : m < gap (lastOdd v x)
      · rw [if_neg (not_le.mpr h),if_pos (hlong.mpr h)]
        ring
      · rw [if_pos (le_of_not_gt h),if_neg (mt hlong.mp h)]
        ring
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_sub_distrib, ← Finset.mul_sum,hf,
        Finset.sum_const,nsmul_eq_mul,mul_one]
      <;> rfl

lemma cyl_weight_long {a t m : ℕ} (ha : 0 < a) (X : ℕ) {v : Tiles}
    (hv : v ∈ terminalLists t) (hb : m < lastBits t v) (u : ℝ) :
    cylWeight a X t m u v =
      prefixWeight m u v * u * ((terminalCyl a X t v).card:ℝ) := by
  calc
    _ = ∑ _x ∈ terminalCyl a X t v, prefixWeight m u v * u := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      obtain ⟨hi,hr⟩ := (mem_terminalCyl hv).mp hx
      have hx' := ha.trans_le (mem_interval.mp hi).1
      have hh := hb.trans_le (terminal_end_gap hx' hr).2.2
      rw [terminal_weight hx' hr,tileWeight,if_neg (not_le.mpr hh)]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

/-! ## The two-cylinder error before the first-failure correction -/

lemma fair_cancel (n b : ℕ) : (2:ℝ)^(n+b) * (fair n * fair b) = 1 := by
  rw [fair,fair, ← pow_add, ← mul_pow]
  norm_num

lemma endMass_nonneg {m : ℕ} {u : ℝ} (ha : Admissible m u) (d : ℕ) :
    0 ≤ endMass m d u := by
  by_cases h : terminalBits d ≤ m
  · exact (div_nonneg (fair_pos _).le (by norm_num)).trans (endMass_bounds ha.2.1 ha.2.2 h).1
  · simp only [endMass,if_neg h]
    exact mul_nonneg ha.2.1 (fair_pos _).le

lemma refTerm_nonneg {m : ℕ} {u : ℝ} (ha : Admissible m u) (t : ℕ) (v : Tiles) :
    0 ≤ refTerm m t u v :=
  mul_nonneg (mul_nonneg (fair_pos _).le (prefixWeight_bounds ha v).1) (endMass_nonneg ha _)

lemma two_error {A₁ A₂ u : ℝ} (h₁ : |A₁| ≤ 1) (h₂ : |A₂| ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) : |A₁-(1-u)*A₂| ≤ 2 := by
  have h₃ : |(1-u)*A₂| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu')]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hu)).trans h₂
  obtain ⟨ha,hb⟩ := abs_le.mp h₁
  obtain ⟨hc,hd⟩ := abs_le.mp h₃
  apply abs_le.mpr
  constructor <;> linarith

lemma term_rounding {m t a : ℕ} {u : ℝ} (ha : 0 < a) (hmu : Admissible m u)
    (X : ℕ) {v : Tiles} (hv : v ∈ terminalLists t) :
    |cylWeight a X t m u v - X*refTerm m t u v| ≤
      4*(2:ℝ)^(v.sum+lastBits t v) * refTerm m t u v := by
  let b := lastBits t v
  let P := prefixWeight m u v
  let n := v.sum
  let U := (2:ℝ)^(n+b)
  let A := ((terminalCyl a X t v).card:ℝ) - (X:ℝ)*fair n*fair b
  let H := endMass m (t-duration v) u
  have hU : 0 < U := by unfold U; positivity
  have hP : 0 ≤ P := (prefixWeight_bounds hmu v).1
  have hw : U * (fair n * fair b) = 1 := fair_cancel _ _
  have hval := (terminal_info hv).1
  have hA : |A| ≤ 1 := cylinder_rounding a X hval (lastBits_pos _ _)
  have href : refTerm m t u v = fair n*P*H := rfl
  by_cases h : b ≤ m
  · let A' := ((cyl a X v (m+1)).card:ℝ) - (X:ℝ)*fair n*fair (m+1)
    have hA' : |A'| ≤ 1 := cylinder_rounding a X hval (Nat.succ_pos _)
    have hH : H = fair b - (1-u)*fair (m+1) := if_pos h
    have h₀ : cylWeight a X t m u v-X*refTerm m t u v = P*(A-(1-u)*A') := by
      rw [cyl_weight_short ha X hv h,href,hH]
      dsimp only [P,A,A']
      ring
    have hh : fair b/2 ≤ H := (endMass_bounds hmu.2.1 hmu.2.2
      (d:=t-duration v) h).1
    have h₁ : 1/2 ≤ U*(fair n*H) := by
      have h₂ := mul_le_mul_of_nonneg_left hh (mul_pos hU (fair_pos n)).le
      linarith
    rw [h₀,abs_mul,abs_of_nonneg hP,href]
    change P*|A-(1-u)*A'| ≤ 4*U*(fair n*P*H)
    exact (mul_le_mul_of_nonneg_left (two_error hA hA' hmu.2.1 hmu.2.2) hP).trans
      (by linarith [mul_le_mul_of_nonneg_left h₁ hP])
  · have hH : H = u*fair b := if_neg h
    have h₀ : cylWeight a X t m u v-X*refTerm m t u v = P*u*A := by
      rw [cyl_weight_long ha X hv (lt_of_not_ge h),href,hH]
      dsimp only [P,A]
      ring
    have hpu := mul_nonneg hP hmu.2.1
    rw [h₀,abs_mul,abs_of_nonneg hpu,href,hH]
    change P*u*|A| ≤ 4*U*(fair n*P*(u*fair b))
    calc
      _ ≤ P*u := mul_le_of_le_one_right hpu hA
      _ ≤ 4*(P*u) := by linarith
      _ = 4*(P*u)*(U*(fair n*fair b)) := by rw [hw,mul_one]
      _ = _ := by ring

theorem linear_count_bound {m t a : ℕ} {u : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hmu : Admissible m u) (X : ℕ) :
    |linearWeight a X t m u - (X:ℝ)*positiveRef m t u| ≤
      16 * two (aStar*t)*positiveRef m t u := by
  have href : positiveRef m t u = ∑ v ∈ terminalLists t, refTerm m t u v := rfl
  rw [linear_weight_sum ha ht,href,Finset.mul_sum,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum ?_
  intro v hv
  have h₀ : ((v.sum + lastBits t v : ℕ):ℝ) ≤ aStar*t+2 := by
    rw [Nat.cast_add]
    exact terminal_budget hv
  have h₁ := two_mono h₀
  have htwo : two 2 = 4 := by have hh := two_nat 2; norm_num at hh; exact hh
  rw [two_nat,two_add,htwo] at h₁
  exact (term_rounding ha hmu X hv).trans
    (mul_le_mul_of_nonneg_right (by linarith) (refTerm_nonneg hmu _ _))

end Hailstone
end
