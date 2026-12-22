import HigherReconstruction.DiagonalBRTVNativeAllKoszulConeMatrix31
import HigherReconstruction.DiagonalBRTVExactDrinfeldStrictClosedDirectInvert31
import HigherReconstruction.DiagonalBRTVNativeKoszulRestrictedConeIso31

/-! Any actual strict K arrow with a marked native cone is inverted
by its own common-quotient epsilon. For a genuine native R arrow,
its actual restriction cone has the same marker by the literal
restriction-cone isomorphism. No ordinary localization law is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
set_option maxRecDepth 4700

theorem nativeAllKoszulOrdinaryIsIso_of_nativeMarkedCone31 {A B : KoszulBounded31 F} (f : A ⟶ B)
    (hp : nativeAllKoszulPerfectLabel31 s (nativeKoszulCone31 f)) :
    IsIso ((nativeAllKoszulOrdinaryIngress31 s Q).map f) := by
  let c : (actualKoszulCohsTable31 F).Test A B (nativeKoszulCone31 f) := nativeAllKoszulConeTest31 f
  unfold nativeAllKoszulOrdinaryIngress31
  exact TableHomLift31.exactDrinfeldStrictClosedDirectIsIso31
    (L:=actualKoszulCohsTable31 F) (C:=KoszulBounded31 F)
    (X:=A) (Y:=B) (Z:=nativeKoszulCone31 f) Q id
    (fun {_ _} g => nativeAllKoszulSourceStrictCycle31 g) (fun _ => rfl)
    (fun {_ _ _} g t => nativeAllKoszulSourceStrictCycle_comp31 g t)
    f c (nativeAllKoszulConeTest_f31 f) (nativeAllKoszulConeMatrix31 f) hp

theorem nativeAllKoszulOrdinaryIsIso_of_RperfectCone31 {A B : BoundedCoh R} (f : A ⟶ B)
    (hp : nativePerfectK31 R (chainCone31 f)) :
    IsIso ((nativeAllKoszulOrdinaryIngress31 s Q).map (nativeKoszulHom31 s f)) := by
  let e := (q31 F).mapIso (nativeKoszulRestrictedConeIso31 s f)
  exact nativeAllKoszulOrdinaryIsIso_of_nativeMarkedCone31 s Q (nativeKoszulHom31 s f)
    ((nativeAllKoszulPerfectLabel_iso31 s e).mpr
      (nativeAllKoszulPerfectLabel_of_restriction31 s (chainCone31 f) hp))

#print axioms nativeAllKoszulOrdinaryIsIso_of_nativeMarkedCone31
#print axioms nativeAllKoszulOrdinaryIsIso_of_RperfectCone31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
