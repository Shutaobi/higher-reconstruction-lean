import D5ActualKMSpinPlusWallSourceLaurentFactor
import D5ActualOrdinaryNativeRelativeLineLaurentEquiv

/-! The actual source overlaps are open by their literal composites
with original principal chart arrows. No new localization algebra
or unspecified chart model is used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open Polynomial
universe u
variable (K : Type u) [Field K]

private theorem actualKMSpinPlusWallMixedFactorOpen
    (a : Polynomial (ActualKMSpinPlusWallBase K))
    (f : Localization.Away a →+* ActualKMSpinPlusWallUMixed K)
    (hf : ∀ x, f (algebraMap _ _ x) = actualKMSpinPlusWallUMixedBase K x) :
    IsOpenImmersion (exactSpecMap f) := by
  have h : f.comp (algebraMap _ (Localization.Away a)) = actualKMSpinPlusWallUMixedBase K :=
    RingHom.ext hf
  have hcomp : exactSpecMap f ≫ exactPrincipalSpec a =
      exactPrincipalSpec (actualKMSpinPlusWallUMixedDenom K) := by
    simpa only [exactSpecMap,exactPrincipalSpec,actualKMSpinPlusWallUMixedBase,
      ← Spec.map_comp,← CommRingCat.ofHom_comp] using
      congrArg (fun g : Polynomial (ActualKMSpinPlusWallBase K) →+* ActualKMSpinPlusWallUMixed K =>
        Spec.map (CommRingCat.ofHom g)) h
  letI : IsOpenImmersion (exactPrincipalSpec a) := exactPrincipalSpec_open a
  letI : IsOpenImmersion (exactSpecMap f ≫ exactPrincipalSpec a) := by
    rw [hcomp]
    exact exactPrincipalSpec_open (actualKMSpinPlusWallUMixedDenom K)
  exact IsOpenImmersion.of_comp (exactSpecMap f) (exactPrincipalSpec a)

theorem actualKMSpinPlusWallUOpenToMixed_isOpen :
    IsOpenImmersion (exactSpecMap (actualKMSpinPlusWallUOpenToMixed K)) :=
  actualKMSpinPlusWallMixedFactorOpen K (actualKMSpinPlusWallUSixthDenom K)
    (actualKMSpinPlusWallUOpenToMixed K) (actualKMSpinPlusWallUOpenToMixed_read K)

theorem actualKMSpinPlusWallVLineToMixed_isOpen :
    IsOpenImmersion (exactSpecMap (actualKMSpinPlusWallVLineToMixed K)) := by
  let B := ActualKMSpinPlusWallBase K
  let f := actualKMSpinPlusWallMixedFromOrdinaryLaurent K
  letI : IsOpenImmersion (exactSpecMap f) :=
    actualKMSpinPlusWallMixedFactorOpen K (X : Polynomial B) f
      (actualKMSpinPlusWallMixedFromOrdinaryLaurent_read K)
  letI : IsOpenImmersion (exactSpecMap (nativeOrdinaryLineInverseRead B)) := nativeOrdinaryLineInverseRead_open B
  have he : exactSpecMap (actualKMSpinPlusWallVLineToMixed K) =
      exactSpecMap f ≫ exactSpecMap (nativeOrdinaryLineInverseRead B) := by
    rw [← actualKMSpinPlusWallVLineToMixed_factors K]
    simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, f, B]
  rw [he]
  infer_instance

#print axioms actualKMSpinPlusWallUOpenToMixed_isOpen
#print axioms actualKMSpinPlusWallVLineToMixed_isOpen
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
