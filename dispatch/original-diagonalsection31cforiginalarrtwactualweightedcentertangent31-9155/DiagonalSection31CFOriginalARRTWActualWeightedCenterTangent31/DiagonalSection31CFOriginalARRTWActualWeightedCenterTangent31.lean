import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualWeightedCenterReflection31

/-! The chart tangent is the perpendicular submodule of the
same original weighted mean/reflection carrier, not a new
center count. An explicit linear splitting recovers the omitted
radial direction of the unit sphere. Later finrank accounting
must use the actual doubled labels in this same submodule. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {J : Type*} [Fintype J]

def cf31ARRTWCenterDotFunctional31 (m : J → ℕ) (u : J → ℝ × ℝ) :
    (J → ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun x := cf31ARRTWCenterDot31 m x u
  map_add' x y := by
    unfold cf31ARRTWCenterDot31
    change (∑ j, (m j : ℝ) * (((x j).1+(y j).1)*(u j).1+((x j).2+(y j).2)*(u j).2)) =
      (∑ j, (m j : ℝ) * ((x j).1*(u j).1+(x j).2*(u j).2)) +
        ∑ j, (m j : ℝ) * ((y j).1*(u j).1+(y j).2*(u j).2)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  map_smul' r x := by
    unfold cf31ARRTWCenterDot31
    change (∑ j, (m j : ℝ) * ((r*(x j).1)*(u j).1+(r*(x j).2)*(u j).2)) =
      r * ∑ j, (m j : ℝ) * ((x j).1*(u j).1+(x j).2*(u j).2)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

def cf31ARRTWWeightedCenterTangent31 (m : J → ℕ) (U : Submodule ℝ (J → ℝ × ℝ))
    (u : J → ℝ × ℝ) : Submodule ℝ U :=
  LinearMap.ker ((cf31ARRTWCenterDotFunctional31 m u).comp U.subtype)

theorem cf31ARRTWCenterOrthogonal_readTangent31 (m : J → ℕ)
    (U : Submodule ℝ (J → ℝ × ℝ)) (u : U) (hu : cf31ARRTWCenterDot31 m u.val u.val = 1)
    (x : U) :
    ∃ t : cf31ARRTWWeightedCenterTangent31 m U u.val,
      t.val.val = cf31ARRTWCenterOrthogonal31 m u.val x.val ∧
      t.val.val + cf31ARRTWCenterDot31 m x.val u.val • u.val = x.val := by
  let d := cf31ARRTWCenterDotFunctional31 m u.val
  let y : U := ⟨cf31ARRTWCenterOrthogonal31 m u.val x.val,
    cf31ARRTWCenterOrthogonal_memSubmodule31 m U u.property x.property⟩
  have hy : y ∈ cf31ARRTWWeightedCenterTangent31 m U u.val := by
    change d (x.val - cf31ARRTWCenterDot31 m x.val u.val • u.val) = 0
    rw [map_sub,map_smul]
    change cf31ARRTWCenterDot31 m x.val u.val -
      cf31ARRTWCenterDot31 m x.val u.val * cf31ARRTWCenterDot31 m u.val u.val = 0
    rw [hu,mul_one,sub_self]
  exact ⟨⟨y,hy⟩,rfl,sub_add_cancel _ _⟩

theorem cf31ARRTWCenterHemisphere_readSubmodule31 (m : J → ℕ)
    (U : Submodule ℝ (J → ℝ × ℝ)) (u : U) (hu : cf31ARRTWCenterDot31 m u.val u.val = 1)
    (t : cf31ARRTWWeightedCenterTangent31 m U u.val)
    (ht : cf31ARRTWCenterDot31 m t.val.val t.val.val < 1) :
    ∃ z : U, z.val = cf31ARRTWCenterHemisphere31 m u.val t.val.val ∧
      cf31ARRTWCenterDot31 m z.val z.val = 1 ∧
      0 < cf31ARRTWCenterDot31 m z.val u.val ∧
      cf31ARRTWCenterOrthogonal31 m u.val z.val = t.val.val := by
  let y : U := ⟨cf31ARRTWCenterHemisphere31 m u.val t.val.val,
    cf31ARRTWCenterHemisphere_memSubmodule31 m U u.property t.val.property⟩
  have h : cf31ARRTWCenterDot31 m t.val.val u.val = 0 := t.property
  have e := cf31ARRTWCenterHemisphere_forward31 m u.val t.val.val hu h ht
  exact ⟨y,rfl,e⟩

#print axioms cf31ARRTWCenterOrthogonal_readTangent31
#print axioms cf31ARRTWCenterHemisphere_readSubmodule31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
