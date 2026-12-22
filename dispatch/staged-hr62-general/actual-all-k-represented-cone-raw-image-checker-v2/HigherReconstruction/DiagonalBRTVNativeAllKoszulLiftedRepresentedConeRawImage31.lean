import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftedRepresentedConeRawRead31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectConeRoofImage31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawMapAtSurjective31
import HigherReconstruction.DiagonalBRTVTableHomLiftRepresentedImageOfRawSurj31

/-! Instantiate the exact abstract image checker at the original bounded K
labels, marked represented cone property, and raw signed perfect divisor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4700

def nativeAllKoszulLiftedRepresentedConeFamily_eq_rawImage31 :=
  TableHomLift31.drinfeld34RepresentedConeFamily_eq_rawImageOfSurj31
    (T:=actualKoszulCohsTable31 F) (nativeAllKoszulFullRawHZero31 F)
    (nativeAllKoszulPerfectLabel31 s) (nativeAllKoszulRawConePerfectDivisor31 s)
    (by rintro ⟨A⟩; exact ⟨A, rfl⟩)
    (fun A B => nativeAllKoszulRawHZero_map_surjective31 (A:=A) (B:=B))
    (fun {_ _} f => nativeAllKoszulLiftedRepresentedCone_on_raw_viaStrict31 s f)

#print axioms nativeAllKoszulLiftedRepresentedConeFamily_eq_rawImage31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
