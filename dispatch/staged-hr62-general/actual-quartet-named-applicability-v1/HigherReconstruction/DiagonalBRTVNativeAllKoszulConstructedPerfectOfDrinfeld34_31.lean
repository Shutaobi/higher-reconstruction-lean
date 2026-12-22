import HigherReconstruction.DiagonalBRTVNativeAllKoszulConstructedRawDrinfeld34_31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftedAfterFirstFac31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftedPerfectDenom31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulLiftHZeroFirstLocalization31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectFamilyPreMap31
import HigherReconstruction.DiagonalBRTVIsLocalizationOfCompositeExactImage31

/-! The exact native hK for the *constructed* all-K model follows from
same named Drinfeld §3.4 plus the actual first projective h₁ and the
precise projective Hom lifting input. No separate all-K localization
assumption, and no equality with an arbitrary free-model record. -/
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
theorem nativeAllKoszulConstructedPerfectOnly_of_Drinfeld34_31
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hMap : NativeBoundedProjectiveQAcHomOnto31 R) :
    NativeAllKoszulPublishedPerfectOnly31 s (nativeAllKoszulConstructedPerfect31 s) := by
  let Q := nativeAllKoszulConstructedPerfect31 s
  let J := nativeAllKoszulLiftHZeroToFirst31 F
  let A := nativeAllKoszulOrdinaryAfterFirst31 s Q (nativeAllKoszulOrdinaryQuasiInverts31 s Q)
  let W := nativeKoszulPerfectConeFamily31 s
  let V := W.inverseImage J
  let W₁ := nativeAllKoszulLiftHZeroQuasi31 F
  let V₀ := Table.drinfeld34RepresentedConeFamily31 (liftTable (actualKoszulCohsTable31 F))
    (nativeAllKoszulPerfectLabel31 s)
  let I := Table.drinfeld34LiteralHZeroIngress31 Q
  letI : J.IsLocalization W₁ := nativeAllKoszulLiftHZeroToFirst_isLocalization31 F
  letI : I.IsLocalization V₀ := nativeAllKoszulConstructedRaw_isLocalization31 s Q₁ a h₁ hNamed hMap
  have h : (J ⋙ A).IsLocalization V₀ :=
    Functor.IsLocalization.of_iso (W:=V₀) (nativeAllKoszulLiftedAfterFirstFac31 s Q).symm
  letI : (J ⋙ A).IsLocalization V :=
    (nativeAllKoszulLiftedPerfectDenom_eq31 s Q₁ a h₁) ▸ h
  exact TableHomLift31.isLocalization_of_composite_exactImage31 J A W₁ W V
    (nativeAllKoszulPerfectFamily_eq_preMap31 s)

#print axioms nativeAllKoszulConstructedPerfectOnly_of_Drinfeld34_31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
