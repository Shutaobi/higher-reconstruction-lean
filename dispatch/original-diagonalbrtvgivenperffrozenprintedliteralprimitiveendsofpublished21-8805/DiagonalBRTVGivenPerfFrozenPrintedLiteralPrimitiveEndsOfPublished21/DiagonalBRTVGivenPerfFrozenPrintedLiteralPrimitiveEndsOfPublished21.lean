import HigherReconstruction.DiagonalBRTVGivenPerfFrozenPrintedLiteralPrimitiveEndsOfNamed21
import HigherReconstruction.DiagonalWalkActualStandardFromPublished31

/-! Use the original named ordinary Hochschild inputs for the same
native chosen-probe comparison. No unrelated Uniform, route, or
printed primitive object is inserted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian DiagonalMixed DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Hoch
open Axis.MatrixBar.FirstJet BoundedCoh SYStalk.OmegaCup31
universe u v w
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {D : Type v} {D' : Type w} [Fintype D] [Fintype D']
variable {R R' : Type u} [CommRing R] [CommRing R']
  [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']

theorem actualGivenPerf_frozenPrintedLiteralPrimitiveEnds_of_published21
    (A : Split k I D) (B : Split k J D')
    (e : R ≃ₐ[k] Hyp A.potential) (e' : R' ≃ₐ[k] Hyp B.potential)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hCW : CW93PublishedFiniteStatement31 k R) (hCW' : CW93PublishedFiniteStatement31 k R')
    (hStacks : Fibre.NativeDepthSingletonExtendStacks090R31 (P k I))
    (hStacks' : Fibre.NativeDepthSingletonExtendStacks090R31 (P k J))
    (Js : ∀ C : PointRecovery.Morita.Category.{u,u,0} k, PointRecovery.Morita.Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Jl : ∀ C : PointRecovery.Morita.Category.{u,u,u+1} k, PointRecovery.Morita.Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Ks : OrdinaryKellerGraphLaw31.{u,u,0} k) (Kl : OrdinaryKellerGraphLaw31.{u,u,u+1} k)
    (Ka : LiteralKellerOrdinaryAcrossRight31.{u,u,u+1} k)
    (Kd : LiteralKellerOrdinarySplitGeneration31.{u,u} k)
    (p : OnPerfect (actualSYReferenceSingularity31 k (R:=R)).supported
      (actualSYReferenceSingularity31 k (R:=R')).supported) :
    Zigzag (frozenPrintedLiteralEntryEnd31 A) (frozenPrintedLiteralEntryEnd31 B) :=
  actualGivenPerf_frozenPrintedLiteralPrimitiveEnds_of_named21 A B e e' nz nz'
    hNamed hCW hCW' hStacks hStacks' p
    (actualWalkStandardFromPublished31.{u,u} Js Jl Ks Kl Ka Kd).uniform

#print axioms actualGivenPerf_frozenPrintedLiteralPrimitiveEnds_of_published21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
