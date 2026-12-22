import HigherReconstruction.DiagonalBRTVNativeKoszulRestrictedConeIso31
import HigherReconstruction.DiagonalBRTVNativeKoszulProjectiveArrowCone31

/-! One exact isomorphism on the actual native derived K labels:
the same resolved projective cone, then the same restricted R cone. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 CategoryTheory
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

def nativeKoszulRestrictedResolvedConeDerivedIso31
    {A B : BoundedCoh R} (f : A ⟶ B) (r : NativeKoszulProjectiveArrowLift31 (nativeKoszulHom31 s f)) :
    (q31 F).obj (nativeKoszulProjectiveArrowCone31 r).val ≅
      (q31 F).obj (nativeKoszulObj31 s (chainCone31 f)) :=
  nativeKoszulProjectiveArrowConeDerivedIso31 r ≪≫ (q31 F).mapIso (nativeKoszulRestrictedConeIso31 s f)

#print axioms nativeKoszulRestrictedResolvedConeDerivedIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
