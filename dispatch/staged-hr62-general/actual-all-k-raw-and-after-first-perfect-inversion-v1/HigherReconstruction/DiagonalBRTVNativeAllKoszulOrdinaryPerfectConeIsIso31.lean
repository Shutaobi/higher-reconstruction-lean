import HigherReconstruction.DiagonalBRTVExactDrinfeldStrictClosedDirectInvert31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulConeMatrix31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryIngress31

/-! The same one-step all-K ingress inverts an original strict arrow
whose actual signed native cone is marked perfect. Use the actual cone
matrix and the chosen quotient epsilon, not a localization assumption. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
set_option maxRecDepth 4700

theorem nativeAllKoszulOrdinaryPerfectConeIsIso31 {A B : KoszulBounded31 F} (f : A ⟶ B)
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

#print axioms nativeAllKoszulOrdinaryPerfectConeIsIso31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
