import HigherReconstruction.DiagonalBRTVNativeAllKoszulConstructedPerfect31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectFullPre31
import HigherReconstruction.DiagonalBRTVDrinfeld34PublishedLiteralPretriangulated31

/-! Apply the exact named Drinfeld corollary to the constructed all-K
model, its actual bounded base and its exact actual perfect full
subcategory. This is the raw H⁰ law, before stripping q₁. -/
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

include Q₁ a h₁ in
theorem nativeAllKoszulConstructedRaw_isLocalization31
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hMap : NativeBoundedProjectiveQAcHomOnto31 R) :
    (Table.drinfeld34LiteralHZeroIngress31 (nativeAllKoszulConstructedPerfect31 s)).IsLocalization
      (Table.drinfeld34RepresentedConeFamily31 (liftTable (actualKoszulCohsTable31 F))
        (nativeAllKoszulPerfectLabel31 s)) :=
  hNamed (liftTable (actualKoszulCohsTable31 F)) (nativeAllKoszulPerfectLabel31 s)
    (nativeAllKoszulConstructedPerfect31 s) (nativeAllKoszulConstructedPerfectCarrier31 s)
    nativeAllKoszulLiftPretriangulated31 (nativeAllKoszulPerfectLiftFullPretriangulated31 s Q₁ a h₁ hMap)

#print axioms nativeAllKoszulConstructedRaw_isLocalization31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
