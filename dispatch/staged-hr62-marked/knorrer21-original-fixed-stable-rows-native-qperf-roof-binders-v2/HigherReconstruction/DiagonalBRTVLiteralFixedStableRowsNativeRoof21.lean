import HigherReconstruction.DiagonalBRTVLiteralJointStalkConeCompare21
import HigherReconstruction.DiagonalBRTVLiteralOtherSuspensionOrdinaryPushout21
import HigherReconstruction.DiagonalModuleCatPushoutOfLinearUMP21

/-! The two exact rows and their two original compatibilities used by
the fixed stable-Coker comparison give a pushout on the already chosen
W. The same native projection to W[0] is quasi without needing J'
projective; the later qPerf inversion of the other leg does need it. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory CategoryTheory.Limits
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' W S' : Coh R)
variable (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (bot : Slice R (s.entryCok T.down).M W.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) (b' : J'.M →ₗ[R] W.M)
variable (hl : ∀ x, bot.i (g x) = b' (top.i x)) (hr : ∀ z, bot.p (b' z) = top.p z)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

include hl hr in
theorem literalFixedStableRows_isPushout21 :
    IsPushout (ModuleCat.ofHom g) (ModuleCat.ofHom top.i)
      (ModuleCat.ofHom bot.i) (ModuleCat.ofHom b') := by
  refine moduleCatIsPushoutOfPointwiseLinearUMP21 g top.i bot.i b' hl ?_
  intro D l r h
  exact literalOtherSuspension_ordinaryPushoutR21 s Q T J' W S' top bot g b' hl hr l r h

theorem literalFixedStableRowsSuppliedCoh_eq21 :
    literalSuppliedThirdCokerCoh21 s J' S' top g
      (literalFixedStableRows_isPushout21 s J' W S' top bot g b' hl hr) = W := by
  cases W
  rfl

include hl hr in
def literalFixedStableRowsJointToW21 :
    literalJointRelationStalkCone21 s J' S' top g ⟶ object W :=
  literalSuppliedJointConeToW21 s J' S' top g
    (literalFixedStableRows_isPushout21 s J' W S' top bot g b' hl hr)

theorem literalFixedStableRowsJointToW_quasi21 :
    (quasiIso R) (literalFixedStableRowsJointToW21 s J' W S' top bot g b' hl hr) :=
  literalSuppliedJointConeToW_quasi21 s J' S' top g
    (literalFixedStableRows_isPushout21 s J' W S' top bot g b' hl hr)

#print axioms literalFixedStableRows_isPushout21
#print axioms literalFixedStableRowsSuppliedCoh_eq21
#print axioms literalFixedStableRowsJointToW21
#print axioms literalFixedStableRowsJointToW_quasi21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
