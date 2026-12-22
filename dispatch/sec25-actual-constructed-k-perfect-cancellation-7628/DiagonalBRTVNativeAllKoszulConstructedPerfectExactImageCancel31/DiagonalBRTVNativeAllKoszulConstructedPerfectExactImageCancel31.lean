import HigherReconstruction.DiagonalBRTVNativeAllKoszulConstructedRawDrinfeld34_31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftHZeroFirstLocalization31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftedAfterFirstViaRawClass31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectFamilyLiftedRepresentedImage31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPublishedPerfectOnly31
import HigherReconstruction.DiagonalBRTVIsLocalizationOfCompositeExactImage31

/-! Cancel the original first localization using the exact represented
denominator image on that functor. The actual first localization proof
is an explicit input; the second localization is the conclusion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTable)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable [Fintype I]
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
set_option maxRecDepth 4700

include Q₁ a h₁ in
theorem nativeAllKoszulConstructedPerfectOnly_of_exactRepresentedImage31
    (hH : (nativeAllKoszulLiftHZeroToFirst31 F).IsLocalization (nativeAllKoszulLiftHZeroQuasi31 F))
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hMap : NativeBoundedProjectiveQAcHomOnto31 R) :
    NativeAllKoszulPublishedPerfectOnly31 s (nativeAllKoszulConstructedPerfect31 s) := by
  let Q := nativeAllKoszulConstructedPerfect31 s
  let H := nativeAllKoszulLiftHZeroToFirst31 F
  let J := nativeAllKoszulOrdinaryAfterFirst31 s Q (nativeAllKoszulOrdinaryQuasiInverts31 s Q)
  let I₀ := Table.drinfeld34LiteralHZeroIngress31 Q
  let V := Table.drinfeld34RepresentedConeFamily31 (liftTable (actualKoszulCohsTable31 F))
    (nativeAllKoszulPerfectLabel31 s)
  let W₁ := nativeAllKoszulLiftHZeroQuasi31 F
  let W₂ := nativeKoszulPerfectConeFamily31 s
  have hHJ : H ⋙ J ≅ I₀ :=
    nativeAllKoszulLiftedAfterFirstFac_viaRaw31 s Q
  have hW : W₂ = V.map H :=
    nativeAllKoszulPerfectFamily_eq_liftedRepresentedImage31 s Q₁ a h₁
  letI : H.IsLocalization W₁ := hH
  letI : I₀.IsLocalization V :=
    nativeAllKoszulConstructedRaw_isLocalization31 s Q₁ a h₁ hNamed hMap
  letI : (H ⋙ J).IsLocalization V := Functor.IsLocalization.of_iso (W:=V) hHJ.symm
  exact TableHomLift31.isLocalization_of_composite_exactImage31 H J W₁ W₂ V hW

#print axioms nativeAllKoszulConstructedPerfectOnly_of_exactRepresentedImage31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
