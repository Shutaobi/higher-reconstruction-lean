import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualReflectedParameterOrbits31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualWeightedCenterDimension31

/-! On the actual reflection-fixed Type-II parameter space,
the imaginary mean is identically zero, not an independent
cut. A positive weighted total allows any real mean through
a horizontal constant vector, leaving exactly one real mean
condition. Then the exact sphere tangent removes one dimension. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {J : Type*} [Fintype J]

private theorem cf31ARRTWReflectedMeanY_zero31 (m : J → ℕ) (σ : J ≃ J)
    (mσ : ∀ j, m (σ j) = m j) (u : cf31ARRTWCenterReflected31 σ) :
    cf31ARRTWWeightedCenterMeanY31 m u.val = 0 := by
  have h (j : J) : u.val (σ j) = bar (u.val j) :=
    sub_eq_zero.mp (congrFun (show cf31ARRTWCenterReflection31 σ u.val = 0 from u.property) j)
  let f (j : J) := (m j : ℝ) * (u.val j).2
  have hsum : (∑ j, f (σ j)) = ∑ j, f j := Equiv.sum_comp σ f
  have cancel : (∑ j, f (σ j)) = -∑ j, f j := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change (m (σ j) : ℝ) * (u.val (σ j)).2 = - ((m j : ℝ) * (u.val j).2)
    rw [mσ j,h j]
    exact mul_neg _ _
  change (∑ j, f j) = 0
  have eq : (∑ j, f j) = -∑ j, f j := hsum.symm.trans cancel
  linarith only [eq]

private def cf31ARRTWReflectedMeanX31 (m : J → ℕ) (σ : J ≃ J) :
    cf31ARRTWCenterReflected31 σ →ₗ[ℝ] ℝ :=
  (cf31ARRTWWeightedCenterMeanX31 m).comp (cf31ARRTWCenterReflected31 σ).subtype

private theorem cf31ARRTWReflectedMeanX_surj31 (m : J → ℕ) (σ : J ≃ J) (hN : 0 < ∑ j, m j) :
    Function.Surjective (cf31ARRTWReflectedMeanX31 m σ) := by
  intro r
  let N : ℝ := ∑ j, (m j : ℝ)
  have hn : N ≠ 0 := by
    have p : (0 : ℝ) < ((∑ j, m j) : ℝ) := Nat.cast_pos.mpr hN
    rw [Nat.cast_sum] at p
    exact p.ne'
  let z (_j : J) : ℝ × ℝ := (r/N,0)
  have hz : z ∈ cf31ARRTWCenterReflected31 σ := by
    change cf31ARRTWCenterReflection31 σ z = 0
    funext j
    change (r/N,0) - bar (r/N,0) = (0,0)
    exact sub_eq_zero.mpr (Prod.ext rfl (neg_zero : -(0:ℝ)=0).symm)
  refine ⟨⟨z,hz⟩,?_⟩
  change (∑ j, (m j : ℝ)*(r/N)) = r
  rw [← Finset.sum_mul]
  exact (mul_comm _ _).trans (div_mul_cancel₀ r hn)

private def cf31ARRTWReflectedCenteredKerEquiv31 (m : J → ℕ) (σ : J ≃ J)
    (mσ : ∀ j, m (σ j) = m j) :
    cf31ARRTWWeightedCenteredReflected31 m σ ≃ₗ[ℝ] LinearMap.ker (cf31ARRTWReflectedMeanX31 m σ)
    where
  toFun u := by
    have hu := (cf31ARRTWWeightedCenteredReflected_mem31 m σ u.val).mp u.property
    have hr : u.val ∈ cf31ARRTWCenterReflected31 σ := by
      change cf31ARRTWCenterReflection31 σ u.val = 0
      exact funext fun j => sub_eq_zero.mpr (hu.2.2 j)
    exact ⟨⟨u.val,hr⟩,hu.1⟩
  invFun v := by
    have hs (j : J) : v.val.val (σ j) = bar (v.val.val j) :=
      sub_eq_zero.mp (congrFun (show cf31ARRTWCenterReflection31 σ v.val.val = 0 from v.val.property) j)
    refine ⟨v.val.val,(cf31ARRTWWeightedCenteredReflected_mem31 m σ v.val.val).mpr ?_⟩
    exact ⟨v.property,cf31ARRTWReflectedMeanY_zero31 m σ mσ v.val,hs⟩
  left_inv u := Subtype.ext rfl
  right_inv v := Subtype.ext (Subtype.ext rfl)
  map_add' u v := Subtype.ext (Subtype.ext rfl)
  map_smul' r u := Subtype.ext (Subtype.ext rfl)

theorem cf31ARRTWWeightedCenteredReflected_finrank31 (m : J → ℕ) (σ : J ≃ J)
    (mσ : ∀ j, m (σ j) = m j) (hN : 0 < ∑ j, m j) :
    Module.finrank ℝ (cf31ARRTWWeightedCenteredReflected31 m σ) + 1 =
      Module.finrank ℝ (cf31ARRTWCenterReflected31 σ) := by
  have h := LinearMap.finrank_range_add_finrank_ker (cf31ARRTWReflectedMeanX31 m σ)
  rw [LinearMap.range_eq_top.mpr (cf31ARRTWReflectedMeanX_surj31 m σ hN),finrank_top,Module.finrank_self] at h
  rw [(cf31ARRTWReflectedCenteredKerEquiv31 m σ mσ).finrank_eq]
  exact (Nat.add_comm _ _).trans h

theorem cf31ARRTWTypeIIWeightedTangent_finrank31 {A B : Type*} [Fintype A] [Fintype B]
    (m : J → ℕ) (σ : J ≃ J) (mσ : ∀ j, m (σ j) = m j) (hN : 0 < ∑ j, m j)
    (e : (A ⊕ A) ⊕ B ≃ J) (labels : ∀ j, σ (e j) = e (cf31ARRTWCenterMirrorIndex31 A B j))
    (u : cf31ARRTWWeightedCenteredReflected31 m σ) (hu : cf31ARRTWCenterDot31 m u.val u.val = 1) :
    Module.finrank ℝ (cf31ARRTWWeightedCenterTangent31 m (cf31ARRTWWeightedCenteredReflected31 m σ) u.val) + 2 =
      2 * Fintype.card A + Fintype.card B := by
  have h := cf31ARRTWWeightedCenterTangent_finrank31 m (cf31ARRTWWeightedCenteredReflected31 m σ) u hu
  have h' := cf31ARRTWWeightedCenteredReflected_finrank31 m σ mσ hN
  have h'' := cf31ARRTWCenterReflected_finrank31 σ e labels
  omega

#print axioms cf31ARRTWWeightedCenteredReflected_finrank31
#print axioms cf31ARRTWTypeIIWeightedTangent_finrank31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
