import HigherReconstruction.DiagonalBRTVActualSYReferenceBothChartsOfStacks090R31
import HigherReconstruction.DiagonalBRTVNativeBoundedProjectiveLiftOfAcyclicCone31

/-! Discharge only the bounded-projective lifting input of the printed
two-chart comparison on the same reference singularity model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open FormalDiagonalHessian BRTV BRTV.BoundedCoh BRTV.SYStalk.OmegaCup31 PointRecovery.Morita
variable {k I J R : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  [Fintype J] [CommRing R] [_root_.Algebra k R] [IsLocalRing R]

theorem actualSYReference_bothCharts_of_namedLiteralStacks090R_nativeLift31
    (W : Split k I J) (e : R ≃ₐ[k] Hyp W.potential) (nz : W.potential ≠ 0)
    (q : P k I) (eq : W.potential = q)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hCW : CW93PublishedFiniteStatement31 k R)
    (hStacks : ∀ (ι : Type) [Fintype ι], Fibre.NativeDepthSingletonExtendStacks090R31 (P k ι)) :
    Nonempty (Singularity.Comparison W e (actualSYReferenceSingularity31 k (R:=R))) ∧
    ∃ f : Fibre k R q, Nonempty (Singularity.FullSource f (actualSYReferenceSingularity31 k (R:=R))) :=
  actualSYReference_bothCharts_of_namedLiteralStacks090R31 W e nz q eq hNamed
    (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R) hCW hStacks

#print axioms actualSYReference_bothCharts_of_namedLiteralStacks090R_nativeLift31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
