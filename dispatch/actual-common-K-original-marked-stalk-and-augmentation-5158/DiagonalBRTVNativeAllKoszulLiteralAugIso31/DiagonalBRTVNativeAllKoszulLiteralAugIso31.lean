import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryQuasiInverts31
import HigherReconstruction.DiagonalBRTVLiteralKoszulQAug31

/-! Read the actual literal two-term K augmentation in the same
common quotient. It is the original quasi to the literal coker
stalk, prior to any chosen common ordinary localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
set_option maxRecDepth 4700

def nativeAllKoszulLiteralAugIso31 (V : Z2.Label F) (a : Affine F) :=
  let f := literalKoszulStrictAug31 s V
  letI := nativeAllKoszulOrdinaryQuasiIsIso31 s Q f (literalKoszulAugQuasi31 s V a)
  asIso ((nativeAllKoszulOrdinaryIngress31 s Q).map f)

theorem nativeAllKoszulLiteralAugIso_hom31 (V : Z2.Label F) (a : Affine F) :
    (nativeAllKoszulLiteralAugIso31 s Q V a).hom =
      (nativeAllKoszulOrdinaryIngress31 s Q).map (literalKoszulStrictAug31 s V) := rfl

#print axioms nativeAllKoszulLiteralAugIso31
#print axioms nativeAllKoszulLiteralAugIso_hom31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
