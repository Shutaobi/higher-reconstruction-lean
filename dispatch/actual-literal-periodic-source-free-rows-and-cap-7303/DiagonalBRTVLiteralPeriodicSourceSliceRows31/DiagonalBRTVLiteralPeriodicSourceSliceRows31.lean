import HigherReconstruction.DiagonalBRTVLiteralCokerIteratedConnecting31
import HigherReconstruction.DiagonalBRTVLiteralOddStalkMiddleProjective31
import HigherReconstruction.DiagonalBRTVLiteralEvenStalkMiddleProjective31

/-! The two original parity projective terms and their short exact
augmentation maps, with the very same parity selector as the checked
Coker connecting iterate. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

def actualLiteralPeriodicSourceMiddle31 : Bool → Coh R
  | false => s.actualLiteralEvenFreeCoh31 Q
  | true => s.literalShiftFreeCoh31 Q

def actualLiteralPeriodicSourceProj31 (e : Bool) :
    (actualLiteralPeriodicSourceMiddle31 s Q e).M →ₗ[R]
      (actualLiteralConnectingParityCoker31 s Q e).M := by
  cases e
  · exact actualLiteralEvenProjR31 s Q
  · exact literalShiftProjR31 s Q

def actualLiteralPeriodicSourceIncl31 (e : Bool) :
    (actualLiteralConnectingParityCoker31 s Q (Bool.not e)).M →ₗ[R]
      (actualLiteralPeriodicSourceMiddle31 s Q e).M := by
  cases e
  · exact actualLiteralEvenInclR31 s Q
  · exact literalShiftInclR31 s Q

theorem actualLiteralPeriodicSourceProj_surjective31 (e : Bool) :
    Function.Surjective (actualLiteralPeriodicSourceProj31 s Q e) := by
  cases e
  · exact actualLiteralEvenProjR_surjective31 s Q
  · exact literalShiftProjR_surjective31 s Q

theorem actualLiteralPeriodicSourceIncl_injective31 [Fintype I] (a : Affine F) (e : Bool) :
    Function.Injective (actualLiteralPeriodicSourceIncl31 s Q e) := by
  cases e
  · exact actualLiteralEvenInclR_injective31 s Q a
  · exact literalShiftInclR_injective31 s Q (actualLiteralShiftDZeroInjective_of_affine31 a Q)

theorem actualLiteralPeriodicSource_exact31 (e : Bool) (x : (actualLiteralPeriodicSourceMiddle31 s Q e).M) :
    actualLiteralPeriodicSourceProj31 s Q e x = 0 ↔
      ∃ u, actualLiteralPeriodicSourceIncl31 s Q e u = x := by
  cases e
  · exact actualLiteralEvenCoh_exact31 s Q x
  · exact literalShiftCoh_exact31 s Q x

theorem actualLiteralPeriodicSourceMiddle_projective31 (e : Bool) :
    Module.Projective R (actualLiteralPeriodicSourceMiddle31 s Q e).M := by
  cases e
  · exact actualLiteralEvenStalkMiddle_nativeProjective31 s Q 0
  · exact actualLiteralOddStalkMiddle_nativeProjective31 s Q 0

#print axioms actualLiteralPeriodicSourceProj_surjective31
#print axioms actualLiteralPeriodicSourceIncl_injective31
#print axioms actualLiteralPeriodicSource_exact31
#print axioms actualLiteralPeriodicSourceMiddle_projective31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
