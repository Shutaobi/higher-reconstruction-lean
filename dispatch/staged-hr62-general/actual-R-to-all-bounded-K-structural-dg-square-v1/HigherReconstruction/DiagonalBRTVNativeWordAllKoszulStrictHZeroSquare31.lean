import HigherReconstruction.DiagonalBRTVNativeWordAllKoszulStrict31
import HigherReconstruction.DiagonalBRTVNativeBoundedZeroIngress31
import HigherReconstruction.DiagonalBRTVStrictConeFunctorHZeroLadders31

/-! The actual R zero-word inclusion and the actual strict
restriction along π give the same H⁰ square because their whole
graded maps are already equal. No derived equivalence is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (strictConeHZeroSquareIso31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
set_option maxRecDepth 4700

def nativeWordAllKoszulZeroStrictHZeroSquare31 :=
  strictConeHZeroSquareIso31 (nativeBoundedZeroIngress31 k (nativePerfectK31 R))
    (nativeWordAllKoszulStrict31 s Q) (nativeKoszulRestrictionZeroStrict31 s (nativePerfectK31 R))
    Q.ingress (fun A B n x => by
      rcases x with ⟨z⟩
      exact nativeWordAllKoszulStrict_zero31 s Q (A:=A) (B:=B) n z)

#print axioms nativeWordAllKoszulZeroStrictHZeroSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
