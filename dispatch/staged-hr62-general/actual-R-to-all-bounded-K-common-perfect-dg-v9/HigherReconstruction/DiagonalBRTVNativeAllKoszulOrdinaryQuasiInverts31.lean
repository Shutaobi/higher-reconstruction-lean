import HigherReconstruction.DiagonalBRTVExactDrinfeldStrictClosedDirectInvert31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulConeMatrix31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulConeAcyclic31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulAcyclicMarker31

/-! Inversion of actual native K quasi-isomorphisms already follows from
the genuine all-bounded K cone and the common quotient's chosen epsilon.
The further ordinary Verdier localization law is not used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
set_option maxRecDepth 4700

theorem nativeAllKoszulOrdinaryQuasiIsIso31 {A B : KoszulBounded31 F} (f : A ⟶ B)
    (hf : quasi31 F f) : IsIso ((nativeAllKoszulOrdinaryIngress31 s Q).map f) := by
  let c : (actualKoszulCohsTable31 F).Test A B (nativeKoszulCone31 f) := nativeAllKoszulConeTest31 f
  have hp := nativeAllKoszulPerfectLabel_of_acyclic31 s (nativeKoszulCone31 f)
    ((nativeAllKoszulCone_acyclic_iff31 f).mpr hf)
  unfold nativeAllKoszulOrdinaryIngress31
  exact TableHomLift31.exactDrinfeldStrictClosedDirectIsIso31
    (L:=actualKoszulCohsTable31 F) (C:=KoszulBounded31 F)
    (X:=A) (Y:=B) (Z:=nativeKoszulCone31 f) Q id
    (fun {_ _} g => nativeAllKoszulSourceStrictCycle31 g) (fun _ => rfl)
    (fun {_ _ _} g t => nativeAllKoszulSourceStrictCycle_comp31 g t)
    f c (nativeAllKoszulConeTest_f31 f) (nativeAllKoszulConeMatrix31 f) hp

theorem nativeAllKoszulOrdinaryQuasiInverts31 :
    (quasi31 F).IsInvertedBy (nativeAllKoszulOrdinaryIngress31 s Q) := by
  intro A B f hf
  exact nativeAllKoszulOrdinaryQuasiIsIso31 s Q f hf

#print axioms nativeAllKoszulOrdinaryQuasiIsIso31
#print axioms nativeAllKoszulOrdinaryQuasiInverts31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
