import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftedRepresentedConeRawRead31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectConeRoofImage31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawMapAtHits31
import HigherReconstruction.DiagonalBRTVTableHomLiftRepresentedImageOfLabelHits31

/-! The original bare K label is held fixed while reading representatives.
All wrapped functor-Hom transports take place in the abstract checker. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4700

def nativeAllKoszulLiftedRepresentedConeFamily_eq_rawImage31 :=
  TableHomLift31.drinfeld34RepresentedConeFamily_eq_rawImageOfLabelHits31
    (T:=actualKoszulCohsTable31 F) (nativeAllKoszulFullRawHZero31 F) id
    (fun _ => rfl)
    (fun {_ _} f => nativeAllKoszulRawMapAt31 f)
    (fun {_ _} _ => rfl)
    (fun {A B} x => nativeAllKoszulRawMapAt_hits31 (A:=A) (B:=B) x)
    (nativeAllKoszulPerfectLabel31 s) (nativeAllKoszulRawConePerfectDivisor31 s)
    (by rintro ⟨A⟩; exact ⟨A, rfl⟩)
    (fun {_ _} f => nativeAllKoszulLiftedRepresentedCone_on_raw_viaStrict31 s f)

#print axioms nativeAllKoszulLiftedRepresentedConeFamily_eq_rawImage31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
