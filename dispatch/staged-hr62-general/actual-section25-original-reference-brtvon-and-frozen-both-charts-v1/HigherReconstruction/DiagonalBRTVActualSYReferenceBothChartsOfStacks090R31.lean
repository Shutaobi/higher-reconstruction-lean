import HigherReconstruction.DiagonalBRTVActualSYReferenceBRTVonOfStacks090R31
import HigherReconstruction.DiagonalSelectedTwMixed

/-! The two charts in the frozen theorem, not a fresh transport:
the normalizer's adjusted presentation and the unchanged original
Fibre.ofEquiv both land in the same fixed actual reference model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open FormalDiagonalHessian BRTV BRTV.BoundedCoh BRTV.SYStalk.OmegaCup31 PointRecovery.Morita
variable {k I J R : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype J] [CommRing R] [_root_.Algebra k R] [IsLocalRing R]

theorem actualSYReference_bothCharts_of_namedLiteralStacks090R31
    (W : Split k I J) (e : R ≃ₐ[k] Hyp W.potential) (nz : W.potential ≠ 0)
    (q : P k I) (eq : W.potential = q)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hLift : NativeBoundedProjectiveLiftStacks0649_31 R)
    (hCW : CW93PublishedFiniteStatement31 k R)
    (hStacks : ∀ (ι : Type) [Fintype ι], Fibre.NativeDepthSingletonExtendStacks090R31 (P k ι)) :
    Nonempty (Singularity.Comparison W e (actualSYReferenceSingularity31 k (R:=R))) ∧
    ∃ f : Fibre k R q, Nonempty (Singularity.FullSource f (actualSYReferenceSingularity31 k (R:=R))) :=
  both_charts W (actualSYReferenceSingularity31 k (R:=R))
    (actualSYReferenceBRTVon_of_namedLiteralStacks090R31 hNamed hLift hCW hStacks) e nz q eq

#print axioms actualSYReference_bothCharts_of_namedLiteralStacks090R31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
