import D5ActualOriginalOldSameUProjectorTransport
import D5ActualTransportedFunctionalExactSections

/-! The canonical chosen old functional transport is literally
transport along its two original scheme isomorphisms. This also
pins the old window of each actual native open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {U : (independentOldRawScheme K).Modules}

def nativeD5OriginalOldSameUOldWindow (W : (literalSixChartScheme K).Opens) :
    (independentOldRawScheme K).Opens :=
  (nativeD5IndependentOldActualGraphInput K).independentIso.inv ⁻¹ᵁ
    ((nativeToIndependentOldRawIso K).inv ⁻¹ᵁ W)

theorem nativeD5OriginalOldSameUTransportedProjection_reads_two
    (p : U ⟶ nativeStructureModule (independentOldRawScheme K)) :
    nativeD5OriginalOldSameUTransportedProjection K p =
      nativeActualFunctionalTransportAlongIso (nativeToIndependentOldRawIso K)
        (nativeActualFunctionalTransportAlongIso (nativeD5IndependentOldActualGraphInput K).independentIso p) := by
  let e₁ := (nativeD5IndependentOldActualGraphInput K).independentIso
  let e₂ := nativeToIndependentOldRawIso K
  let F₁ := nativeActualBundleTransportAlongIso e₁
  let F₂ := nativeActualBundleTransportAlongIso e₂
  let u₁ := nativeActualBundleStructureIsoAlongIso e₁
  let u₂ := nativeActualBundleStructureIsoAlongIso e₂
  change F₂.map (F₁.map p) ≫ (F₂.map u₁.hom ≫ u₂.hom) =
    F₂.map (F₁.map p ≫ u₁.hom) ≫ u₂.hom
  rw [F₂.map_comp, Category.assoc]

#print axioms nativeD5OriginalOldSameUOldWindow
#print axioms nativeD5OriginalOldSameUTransportedProjection_reads_two
end HigherReconstruction.D5ActualAffine
end
