import D5ActualOriginalOldSameUEndDegreeTwoForwardCohRepresentative
import D5ActualOriginalOldSameUEndDegreeTwoForwardClassChoiceIndependent

/-! An ordinary map from the actual original top H² Čech quotient
to the literal Q₂ section quotient of the same native column. A
representative with second-cokernel section z is sent to [-z].
The two existence rows and the separate choice-independence row
are kept explicit. No assertion about RΓ or positive vanishing. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable (P : NativeD5OriginalOldSameUEndTopColumnTwo K U)
variable
  (row₂ : Function.Exact
    (nativeD5OriginalCechSectionDifferential K P.1.J (nativeD5OriginalOldSameUEndDegreeTwoTopOpen K) 1)
    (nativeD5OriginalCechSectionDifferential K P.1.J (nativeD5OriginalOldSameUEndDegreeTwoTopOpen K) 2))
  (row₁ : Function.Exact
    (nativeD5OriginalCechSectionDifferential K P.2.1.J (nativeD5OriginalOldSameUEndDegreeTwoTopOpen K) 0)
    (nativeD5OriginalCechSectionDifferential K P.2.1.J (nativeD5OriginalOldSameUEndDegreeTwoTopOpen K) 1))

local notation "T₀" => nativeD5OriginalOldSameUEndTopBundleTwo K U
local notation "V₀" => nativeD5OriginalOldSameUEndDegreeTwoTopOpen K

def nativeD5OriginalOldSameUEndDegreeTwoForwardCohSection
    (h : nativeD5OriginalEndSheafTopPositiveCoh K T₀ 1) :
    NativeD5OriginalOldSameUEndTopSectionTwo K U P :=
  Classical.choose (Classical.choose_spec
    (nativeD5OriginalOldSameUEnd_degreeTwoCohClass_hasForwardRepresentative K U P h row₂ row₁))

theorem nativeD5OriginalOldSameUEnd_degreeTwoForwardCohSection_spec
    (h : nativeD5OriginalEndSheafTopPositiveCoh K T₀ 1) :
    ∃ x : NativeD5OriginalOldSameUEndTopCycleTwo K U,
      nativeD5OriginalEndCechTopCohTwoClass K T₀ x = h ∧
      nativeD5OriginalOldSameUEndDegreeTwoRepresents K U P
        (nativeD5OriginalOldSameUEndDegreeTwoForwardCohSection K U P row₂ row₁ h) x := by
  let w := nativeD5OriginalOldSameUEnd_degreeTwoCohClass_hasForwardRepresentative K U P h row₂ row₁
  exact ⟨Classical.choose w, Classical.choose_spec (Classical.choose_spec w)⟩

def nativeD5OriginalOldSameUEndDegreeTwoForwardCohMap
    (h : nativeD5OriginalEndSheafTopPositiveCoh K T₀ 1) :
    NativeD5OriginalOldSameUEndTopActualSectionQuotientTwo K U P :=
  nativeD5OriginalOldSameUEndTopActualSectionClassTwo K U P
    (-(nativeD5OriginalOldSameUEndDegreeTwoForwardCohSection K U P row₂ row₁ h))

theorem nativeD5OriginalOldSameUEnd_degreeTwoForwardCohMap_read
    (row₀ : Function.Exact (nativeD5OriginalCechSectionDifferential K P.1.J V₀ 0)
      (nativeD5OriginalCechSectionDifferential K P.1.J V₀ 1))
    (h : nativeD5OriginalEndSheafTopPositiveCoh K T₀ 1)
    (x : NativeD5OriginalOldSameUEndTopCycleTwo K U)
    (z : NativeD5OriginalOldSameUEndTopSectionTwo K U P)
    (hx : nativeD5OriginalEndCechTopCohTwoClass K T₀ x = h)
    (hz : nativeD5OriginalOldSameUEndDegreeTwoRepresents K U P z x) :
    nativeD5OriginalOldSameUEndDegreeTwoForwardCohMap K U P row₂ row₁ h =
      nativeD5OriginalOldSameUEndTopActualSectionClassTwo K U P (-z) := by
  let w := nativeD5OriginalOldSameUEndDegreeTwoForwardCohSection K U P row₂ row₁ h
  obtain ⟨y, hy, hw⟩ :=
    nativeD5OriginalOldSameUEnd_degreeTwoForwardCohSection_spec K U P row₂ row₁ h
  change nativeD5OriginalOldSameUEndTopActualSectionClassTwo K U P (-w) =
    nativeD5OriginalOldSameUEndTopActualSectionClassTwo K U P (-z)
  exact nativeD5OriginalOldSameUEnd_degreeTwoForwardClass_choiceIndependent
    K U P y x w z row₀ hw hz (hx.trans hy.symm)

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoForwardCohSection_spec
#print axioms nativeD5OriginalOldSameUEndDegreeTwoForwardCohMap
#print axioms nativeD5OriginalOldSameUEnd_degreeTwoForwardCohMap_read
end HigherReconstruction.D5ActualAffine
end
