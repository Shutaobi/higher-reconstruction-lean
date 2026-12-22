import D5ActualOriginalOldSameUEndDegreeTwoTopColumnTyping
import D5ActualOriginalOldSameUEndDegreeTwoRepresentationAdd
import D5ActualOriginalOldSameUEndDegreeTwoSectionProjectionAdd

/-! Specialize the two genuine addition reads to the original top
cycle kernel and its very same Q₂ projection. No forward map or
additive equivalence of cohomology quotients is assumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable (P : NativeD5OriginalOldSameUEndTopColumnTwo K U)
local notation "T₀" => nativeD5OriginalOldSameUEndTopBundleTwo K U
local notation "V₀" => nativeD5OriginalOldSameUEndDegreeTwoTopOpen K

local instance : CommRing (chartRing V₀) :=
  show CommRing ((literalSixChartScheme K).presheaf.obj (op V₀) : Type u) from inferInstance

theorem nativeD5OriginalOldSameUEnd_degreeTwoTopRepresents_add
    (x y : NativeD5OriginalOldSameUEndTopCycleTwo K U)
    (z z' : NativeD5OriginalOldSameUEndTopSectionTwo K U P)
    (hx : nativeD5OriginalOldSameUEndDegreeTwoRepresents K U P z x)
    (hy : nativeD5OriginalOldSameUEndDegreeTwoRepresents K U P z' y) :
    nativeD5OriginalOldSameUEndDegreeTwoRepresents K U P (z + z') (x + y) := by
  let E : (literalSixChartScheme K).Modules :=
    @nativeActualMeetEndModuleSheaf (literalSixChartScheme K) T₀
  change nativeD5OriginalCechDegreeTwoRepresentsOn K (E := E) P V₀
    (z + z') (x.val + y.val)
  exact nativeD5OriginalCechDegreeTwoRepresentsOn_add K (E := E) P V₀
    z z' x.val y.val hx hy

theorem nativeD5OriginalOldSameUEnd_degreeTwoTopActualSectionClass_neg_add
    (z z' : NativeD5OriginalOldSameUEndTopSectionTwo K U P) :
    nativeD5OriginalOldSameUEndTopActualSectionClassTwo K U P (-(z + z')) =
      @Add.add _ (nativeD5OriginalOldSameUEndTopActualSectionQuotientAddTwo K U P)
        (nativeD5OriginalOldSameUEndTopActualSectionClassTwo K U P (-z))
        (nativeD5OriginalOldSameUEndTopActualSectionClassTwo K U P (-z')) :=
  @nativeActualSecondCokernelSectionClass_neg_add (literalSixChartScheme K)
    (@nativeActualMeetEndModuleSheaf (literalSixChartScheme K) T₀) P V₀ z z'

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoTopRepresents_add
#print axioms nativeD5OriginalOldSameUEnd_degreeTwoTopActualSectionClass_neg_add
end HigherReconstruction.D5ActualAffine
end
