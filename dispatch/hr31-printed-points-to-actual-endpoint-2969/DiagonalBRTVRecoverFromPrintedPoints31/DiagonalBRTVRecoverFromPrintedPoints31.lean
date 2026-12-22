import HigherReconstruction.DiagonalBRTVComparisonAtPrintedPointEligible31
import HigherReconstruction.DiagonalBRTVOnPerfect

/-! Same original unmarked recovery chain with only the chosen marked
data the frozen proof actually consumes. The conclusion and the
OnPerfect route are unchanged. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open PointRecovery.Morita PointRecovery.Morita.Hoch
open Axis.MatrixBar.FirstJet BRTV
universe u w w'
variable {k : Type u} [Field k] [CharZero k]
  {I I' : Type u} {J : Type w} {J' : Type w'}
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  [Fintype J] [Fintype J'] (A : Split k I J) (B : Split k I' J')
set_option maxRecDepth 4500
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000

variable {R₀ R₁ : Type u} [CommRing R₀] [CommRing R₁]
  [_root_.Algebra k R₀] [_root_.Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
  {e : R₀ ≃ₐ[k] Hyp A.potential} {e' : R₁ ≃ₐ[k] Hyp B.potential}
  {S : Singularity k R₀} {T : Singularity k R₁}

theorem recover_fromPrintedPoints31
    (s : A.o.isSome = true ∨ B.o.isSome = true → ∃ a : k, a*a = -1)
    {nz : A.potential ≠ 0} {nz' : B.potential ≠ 0}
    (U : Singularity.ComparisonAtPrintedPoint31 A e S nz)
    (V : Singularity.ComparisonAtPrintedPoint31 B e' T nz')
    (H : Hoch.Uniform.{u,u} k) (p : OnPerfect S.supported T.supported) :
    A.normalized.Recovered B.normalized :=
  A.recover_uniform B s H
    ((U.restrict31.some.trans (p.descend U.eligible31 V.eligible31)).trans V.restrict31.some.symm)

#print axioms recover_fromPrintedPoints31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
