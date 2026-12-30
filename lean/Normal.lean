import ClusterTails

/-!
# The last MGF argument in §20 (Theorem 23)
Uncompiled proof draft. NormalTaylor and NearOneTransfer are explicit
inputs. The conclusion here is the MGF limit, prior to applying a
continuity theorem for probability laws.
-/
noncomputable section
open Finset Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Hailstone

/-- F(s) from the optimization over z = exp y in (0,1). -/
def normalProfile (m : ℕ) (s : ℝ) : ℝ :=
  sInf ((fun z : ℝ =>
    (Real.log (partitionZ m (Real.exp s) z)-theta*Real.log (2*z))/(1+theta))
    '' Set.Ioo 0 1)

def NormalTaylor : Prop :=
  ∃ η C₀ : ℝ, 0 < η ∧ 0 < C₀ ∧ ∀ m : ℕ, 2 ≤ m → ∀ s : ℝ, |s| ≤ η →
    |normalProfile m s - normalProfile m 0 -
      q^m/(1+theta)*s - clusterVariance m*s^2/2| ≤ C₀*q^m*|s|^3

def NearOneTransfer (a t m : ℕ → ℕ) : Prop :=
  ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) →
    Tendsto (fun X => survivorPGF (a X) X (t X) (m X) (Real.exp (s X)) /
      Real.exp ((t X:ℝ)*(normalProfile (m X) (s X)-normalProfile (m X) 0))) atTop (𝓝 1)

def standardizedMGF (a X t m : ℕ) (b : ℝ) :=
  (∑ x ∈ survivors a X t,
    Real.exp (b*(((clusters m t x:ℝ)-intensity t m)/Real.sqrt ((t:ℝ)*clusterVariance m)))) /
      (survivors a X t).card

lemma centered_formula (a X t m : ℕ) (b : ℝ) :
    let s := b/Real.sqrt ((t:ℝ)*clusterVariance m)
    standardizedMGF a X t m b =
      survivorPGF a X t m (Real.exp s) * Real.exp (-s*intensity t m) := by
  let v := Real.sqrt ((t:ℝ)*clusterVariance m)
  let s := b/v
  have he (x : ℕ) : Real.exp (b*(((clusters m t x:ℝ)-intensity t m)/v)) =
      (Real.exp s)^clusters m t x * Real.exp (-s*intensity t m) := by
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    unfold s
    ring
  change (∑ x ∈ survivors a X t, Real.exp (b*(((clusters m t x:ℝ)-intensity t m)/v))) /
    (survivors a X t).card = survivorPGF a X t m (Real.exp s) * Real.exp (-s*intensity t m)
  simp only [he, ← Finset.sum_mul, survivorPGF,weightedCount,div_mul_eq_mul_div]

lemma standard_scale_zero {t m : ℕ → ℕ} (hm : ∀ᶠ X in atTop, 2 ≤ m X)
    (hg : Tendsto (fun X => intensity (t X) (m X)) atTop atTop) (b : ℝ) :
    Tendsto (fun X => b / Real.sqrt ((t X:ℝ)*clusterVariance (m X))) atTop (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop ?_
  refine tendsto_atTop.2 ?_
  intro c
  filter_upwards [(growing_variance hm hg).eventually (eventually_ge_atTop (c^2))]
    with X hX
  exact Real.le_sqrt_of_sq_le hX

lemma profile_scaled {t m : ℕ → ℕ} (hm : ∀ᶠ X in atTop, 2 ≤ m X)
    (hg : Tendsto (fun X => intensity (t X) (m X)) atTop atTop)
    (hTaylor : NormalTaylor) (b : ℝ) :
    let s := fun X => b / Real.sqrt ((t X:ℝ)*clusterVariance (m X))
    Tendsto (fun X => (t X:ℝ)*(normalProfile (m X) (s X) - normalProfile (m X) 0) -
      s X*intensity (t X) (m X)) atTop (𝓝 (b^2/2)) := by
  let V := fun X => (t X:ℝ)*clusterVariance (m X)
  let s := fun X => b / Real.sqrt (V X)
  have hv : Tendsto V atTop atTop := growing_variance hm hg
  have hs : Tendsto s atTop (𝓝 0) := standard_scale_zero hm hg b
  obtain ⟨η,C₀,hη,hC,he⟩ := hTaylor
  have hl := (scaled_cubic b hm hg).const_mul C₀
  rw [mul_zero] at hl
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hm,hv.eventually_gt_atTop 0,Metric.tendsto_nhds.mp hs η hη,
    hl.eventually (gt_mem_nhds hδ)] with X hX hpos hsmall htail
  rw [Real.dist_eq,sub_zero] at hsmall
  have ht := he (m X) hX (s X) hsmall.le
  have hid : (V X)*(s X)^2 = b^2 := by
    dsimp only [s]
    rw [div_pow,Real.sq_sqrt hpos.le]
    field_simp <;> ring
  have hid' : (t X:ℝ)*clusterVariance (m X)*(s X)^2 = b^2 := hid
  have heq : (t X:ℝ)*(normalProfile (m X) (s X) - normalProfile (m X) 0) -
      s X*intensity (t X) (m X) - b^2/2 =
      (t X:ℝ)*(normalProfile (m X) (s X) - normalProfile (m X) 0 -
        q^(m X)/(1+theta)*s X - clusterVariance (m X)*(s X)^2/2) := by
    rw [intensity,← hid']
    ring
  rw [Real.dist_eq]
  change |(t X:ℝ)*(normalProfile (m X) (s X) - normalProfile (m X) 0) -
      s X*intensity (t X) (m X) - b^2/2| < δ
  rw [heq,abs_mul,abs_of_nonneg (Nat.cast_nonneg (t X) : 0 ≤ (t X:ℝ))]
  refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans_lt ?_
  change C₀*((t X:ℝ)*q^(m X)*|s X|^3) < δ at htail
  linarith

theorem normal_mgf_of_inputs {a t m : ℕ → ℕ}
    (hm : ∀ᶠ X in atTop, 2 ≤ m X)
    (hg : Tendsto (fun X => intensity (t X) (m X)) atTop atTop)
    (hTaylor : NormalTaylor) (hTransfer : NearOneTransfer a t m) (b : ℝ) :
    Tendsto (fun X => standardizedMGF (a X) X (t X) (m X) b)
      atTop (𝓝 (Real.exp (b^2/2))) := by
  let s := fun X => b / Real.sqrt ((t X:ℝ)*clusterVariance (m X))
  have hs : Tendsto s atTop (𝓝 0) := standard_scale_zero hm hg b
  have hp : Tendsto (fun X => (t X:ℝ) *
      (normalProfile (m X) (s X)-normalProfile (m X) 0) - s X*intensity (t X) (m X))
      atTop (𝓝 (b^2/2)) := profile_scaled hm hg hTaylor b
  have hh := (hTransfer s hs).mul hp.rexp
  rw [one_mul] at hh
  refine hh.congr' (Eventually.of_forall fun X => ?_)
  let K := (t X:ℝ)*(normalProfile (m X) (s X)-normalProfile (m X) 0)
  rw [centered_formula]
  change survivorPGF (a X) X (t X) (m X) (Real.exp (s X)) / Real.exp K *
      Real.exp (K - s X*intensity (t X) (m X)) =
      survivorPGF (a X) X (t X) (m X) (Real.exp (s X)) *
      Real.exp (-(s X)*intensity (t X) (m X))
  rw [Real.exp_sub,neg_mul,Real.exp_neg]
  have hK := Real.exp_pos K
  have hL := Real.exp_pos (s X*intensity (t X) (m X))
  field_simp <;> ring

end Hailstone
end
