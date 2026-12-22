import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryIngress31
import HigherReconstruction.DiagonalBRTVNativeWordAllKoszulStrict31

/-! Read the original ordinary R arrow in the actual Q_all dg
table. This is equality of the literal closed values before taking
classes, and applies in particular to the marked residue stalk. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable {A B : BoundedCoh R}
set_option maxRecDepth 4700
local notation "Kᵣ" => nativePerfectK31 R

theorem nativeAllKoszulRestrictionClosed_read31 (f : A ⟶ B) :
    (((nativeKoszulRestrictionZeroStrict31 s Kᵣ).map A B).app 0
      (ULift.up (nativeCycles A B f).val)).down =
        (nativeAllKoszulSourceStrictCycle31 (nativeKoszulHom31 s f)).val := by
  apply Subtype.ext
  funext i
  apply LinearMap.ext
  intro x
  rfl

variable (Q : NativeAllKoszulPerfectFree31 s)

theorem nativeWordAllKoszulStrict_ordinary31 (f : A ⟶ B) :
    ((nativeWordAllKoszulStrict31 s Q).map A B).app 0
      (zeroWord k Kᵣ (nativeCycles A B f).val) =
    ((Q.ingress.map (nativeKoszulObj31 s A) (nativeKoszulObj31 s B)).app 0)
      (ULift.up (nativeAllKoszulSourceStrictCycle31 (nativeKoszulHom31 s f)).val) := by
  refine (nativeWordAllKoszulStrict_zero31 s Q 0 (nativeCycles A B f).val).trans ?_
  apply congrArg ((Q.ingress.map (nativeKoszulObj31 s A) (nativeKoszulObj31 s B)).app 0)
  apply ULift.ext
  exact nativeAllKoszulRestrictionClosed_read31 s f

#print axioms nativeAllKoszulRestrictionClosed_read31
#print axioms nativeWordAllKoszulStrict_ordinary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
