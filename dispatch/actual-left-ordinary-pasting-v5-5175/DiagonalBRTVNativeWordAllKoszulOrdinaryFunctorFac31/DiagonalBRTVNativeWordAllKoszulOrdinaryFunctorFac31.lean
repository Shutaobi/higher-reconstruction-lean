import HigherReconstruction.DiagonalBRTVNativeWordZeroIngressHZeroFac31
import HigherReconstruction.DiagonalBRTVNativeWordAllKoszulStrictHZeroSquare31
import HigherReconstruction.DiagonalBRTVNativeWordAllKoszulRawTargetFac31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawHZeroIngressFac31
import HigherReconstruction.DiagonalBRTVStrictIngressFunctorPasting31

/-! The actual Word/K ordinary factor is the pasted structural dg
square, raw restriction square and same zero-length arrow readback. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (strictConeFunctorHZero31 strictIngressRawPasting31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
set_option maxRecDepth 4700
local notation "Kᵣ" => nativePerfectK31 R

def nativeWordAllKoszulOrdinary_functor_iso31 :=
  let b := wordHZeroChainFunctor31 k Kᵣ
  let V := nativeWordStandardHZeroFunctor31 k Kᵣ
  let G := strictConeFunctorHZero31 (nativeWordAllKoszulStrict31 s Q)
  let pC := nativeBoundedZeroHZeroFromChain31 k Kᵣ
  let j := strictConeFunctorHZero31 (nativeBoundedZeroIngress31 k Kᵣ)
  let i := nativeKoszulFunctor31 s
  (Functor.associator b V G).symm ≪≫
    Functor.isoWhiskerRight (nativeWordZeroIngressHZeroFac31 k Kᵣ).symm G ≪≫
    Functor.associator pC j G ≪≫
    strictIngressRawPasting31 (pC:=pC) (j:=j) (g:=G)
      (r:=strictConeFunctorHZero31 (nativeKoszulRestrictionZeroStrict31 s Kᵣ))
      (k:=strictConeFunctorHZero31 Q.ingress) (i:=i) (p:=nativeAllKoszulFullRawLiftedHZero31 F)
      (h:=nativeWordAllKoszulZeroStrictHZeroSquare31 s Q)
      (e:=nativeWordAllKoszulRawPublishedSquare31 s) ≪≫
    Functor.isoWhiskerLeft i (nativeAllKoszulRawLiftedIngressFac31 s Q)

#print axioms nativeWordAllKoszulOrdinary_functor_iso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
