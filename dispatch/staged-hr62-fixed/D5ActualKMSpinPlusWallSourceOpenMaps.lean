import D5ActualKMSpinPlusWallSourceLaurentFactor
import D5ActualSpecAwayProductFactorOpen
import D5ActualOrdinaryNativeRelativeLineLaurentEquiv

/-! Both actual source charts meet along the literal D(u·P_uH) by genuine open arrows. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open Polynomial
universe u
variable (K : Type u) [Field K]

theorem actualKMSpinPlusWallUOpenToMixed_isOpen :
    IsOpenImmersion (exactSpecMap (actualKMSpinPlusWallUOpenToMixed K)) := by
  letI : IsLocalization.Away
      (actualKMSpinPlusWallUSixthDenom K * (X : Polynomial (ActualKMSpinPlusWallBase K)))
      (ActualKMSpinPlusWallUMixed K) := by
    rw [mul_comm (actualKMSpinPlusWallUSixthDenom K) X]
    infer_instance
  exact actualSpecAwayProductFactor_isOpen (actualKMSpinPlusWallUSixthDenom K) X
    (actualKMSpinPlusWallUOpenToMixed K) (RingHom.ext (actualKMSpinPlusWallUOpenToMixed_read K))

theorem actualKMSpinPlusWallVLineToMixed_isOpen :
    IsOpenImmersion (exactSpecMap (actualKMSpinPlusWallVLineToMixed K)) := by
  let B := ActualKMSpinPlusWallBase K
  let x : Polynomial B := X
  let d := actualKMSpinPlusWallUSixthDenom K
  let f := actualKMSpinPlusWallMixedFromOrdinaryLaurent K
  letI : IsOpenImmersion (exactSpecMap f) :=
    actualSpecAwayProductFactor_isOpen x d f (RingHom.ext (actualKMSpinPlusWallMixedFromOrdinaryLaurent_read K))
  letI : IsOpenImmersion (exactSpecMap (nativeOrdinaryLineInverseRead B)) := nativeOrdinaryLineInverseRead_open B
  have he : exactSpecMap (actualKMSpinPlusWallVLineToMixed K) =
      exactSpecMap f ≫ exactSpecMap (nativeOrdinaryLineInverseRead B) := by
    rw [← actualKMSpinPlusWallVLineToMixed_factors K]
    simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [he]
  infer_instance

#print axioms actualKMSpinPlusWallUOpenToMixed_isOpen
#print axioms actualKMSpinPlusWallVLineToMixed_isOpen
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
