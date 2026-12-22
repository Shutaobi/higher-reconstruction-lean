import D5ActualOriginalOldSameUExtReflectedAnchoredQuotient

/-! The two literal arrows of the reflected 7433 self-extension
read through the same 7449 inverse construction and the same
middle counit. This does not choose new inclusion/quotient maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
local notation "T₀" =>
  NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U
variable (c : NativeD5OriginalCechSectionSlots K (nativeActualMeetEndModuleSheaf T₀) ⊤ 1)
variable (closed : nativeD5OriginalEndSheafTopDifferential K T₀ 1 c = 0)
local notation "G₀" => nativeD5OriginalOldSameUBundleEquivalence K
local notation "S₀" => nativeD5OriginalSameUExtOrdinaryExactSequence K T₀ c closed
local notation "R₀" => nativeD5OriginalOldSameUExtOrdinaryReflected K U c closed

def nativeD5OriginalOldSameUExtReflectedMiddleIso :
    (G₀).functor.obj (R₀).middle ≅ (S₀).middle :=
  (G₀).counitIso.app (S₀).middle

theorem nativeD5OriginalOldSameUExtReflected_inclusion_map :
    (G₀).functor.map (R₀).inclusion =
      (S₀).inclusion ≫ (nativeD5OriginalOldSameUExtReflectedMiddleIso K U c closed).inv :=
  NativeActualModuleSelfExtension.inverseInclusion_map (G₀).functor S₀
    (nativeD5OriginalOldSameUExtReflectedMiddleIso K U c closed)

theorem nativeD5OriginalOldSameUExtReflected_quotient_map :
    (G₀).functor.map (R₀).quotient =
      (nativeD5OriginalOldSameUExtReflectedMiddleIso K U c closed).hom ≫ (S₀).quotient :=
  NativeActualModuleSelfExtension.inverseQuotient_map (G₀).functor S₀
    (nativeD5OriginalOldSameUExtReflectedMiddleIso K U c closed)

#print axioms nativeD5OriginalOldSameUExtReflectedMiddleIso
#print axioms nativeD5OriginalOldSameUExtReflected_inclusion_map
#print axioms nativeD5OriginalOldSameUExtReflected_quotient_map
end HigherReconstruction.D5ActualAffine
end
