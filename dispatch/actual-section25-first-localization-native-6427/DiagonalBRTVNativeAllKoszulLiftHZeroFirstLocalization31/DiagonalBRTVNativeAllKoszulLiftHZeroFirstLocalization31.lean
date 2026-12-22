import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftHZeroFirstFac31
import HigherReconstruction.DiagonalBRTVActualKoszulRightRead31
import HigherReconstruction.DiagonalBRTVOriginalOrdinaryArrowIsoTransport31
import Mathlib.CategoryTheory.Localization.Equivalence

/-! Transport the already verified K first localization along the actual
same-class Hom-up and quotient equivalence, with its precise quasi family. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31 (liftTable liftTableHZeroEquivalence31)
universe u
variable {k I : Type u} [Field k] (F : P k I)

abbrev nativeAllKoszulLiftHZeroQuasi31 :=
  (nativeKoszulHomotopyQuasi31 F).inverseImage (nativeAllKoszulLiftHZeroHomotopyEquiv31 F).functor

theorem nativeAllKoszulLiftHZeroToFirst_isLocalization31 :
    (nativeAllKoszulLiftHZeroToFirst31 F).IsLocalization (nativeAllKoszulLiftHZeroQuasi31 F) := by
  let E := nativeAllKoszulLiftHZeroHomotopyEquiv31 F
  let H := nativeKoszulHomotopyToDerived31 F
  let W := nativeKoszulHomotopyQuasi31 F
  letI : H.IsLocalization W := nativeKoszulHomotopyToDerived_isLocalization31 F
  letI : W.RespectsIso := MorphismProperty.map_respectsIso (quasi31 F) (nativeKoszulHomotopyProjection31 F)
  apply Functor.IsLocalization.of_equivalence_source H W _ _ E.symm
  · intro A B f hf
    have h := (W.arrow_mk_iso_iff (originalArrowIsoOfNatIso31 E.counitIso f)).mpr hf
    exact ⟨_,_,E.inverse.map f,h,⟨Iso.refl _⟩⟩
  · intro A B f hf
    exact nativeKoszulHomotopyDerived_inverts31 F _ hf
  · exact (Functor.associator E.inverse E.functor H).symm ≪≫
      Functor.isoWhiskerRight E.counitIso H ≪≫ Functor.leftUnitor H

#print axioms nativeAllKoszulLiftHZeroQuasi31
#print axioms nativeAllKoszulLiftHZeroToFirst_isLocalization31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
