import HigherReconstruction.DiagonalBRTVChartMarkedResidueHull31

/-! Compare the actual ordinary chart endomorphisms with the literal
endomorphism dg algebra of the original supported residue object.
Restrict the very same marked chart leg to the unit label, rather than
substituting an arbitrary dg algebra isomorphic in cohomology. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight Axis.MatrixBar.FirstJet
universe u v
variable {k : Type u} [Field k] [CharZero k]
    {I : Type u} {J : Type v} [Fintype I] [DecidableEq I] [Fintype J]
    {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
    {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential} {S : Singularity k R}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5500

theorem chartMarkedEndPath31 (q : Route A.normalized.chart.geometry S.supported)
    (hq : q.carries A.normalized.chart.Kpoint (supportedResidueLabel31 S)) :
    Table.Path (Table.single (ordinaryAlgebra A.normalized.cols))
      (Table.single (S.supported.dg.atLabel (supportedResidueLabel31 S))) := by
  let C := A.normalized.chart
  let x : Unit → C.geometry.Obj := fun _ => C.Kpoint
  let y : Unit → S.supported.Obj := fun _ => supportedResidueLabel31 S
  have one : Table.Path (Table.single (ordinaryAlgebra A.normalized.cols)) (C.geometry.dg.full x) :=
    .right C.wholeIn.arrow
  have two : (C.geometry.dg.full x).Path (S.supported.dg.full y) :=
    q.restrict x y (fun _ => hq)
  exact one.trans two

theorem Comparison.originalMarkedEndPath31 (U : Comparison A e S) (nz : A.potential ≠ 0) :
    Table.Path (Table.single (ordinaryAlgebra A.normalized.cols))
      (Table.single (S.supported.dg.atLabel (supportedResidueLabel31 S))) := by
  obtain ⟨q,hq⟩ := U.restrict_carries_chart_point31 nz
  exact chartMarkedEndPath31 q hq

#print axioms chartMarkedEndPath31
#print axioms Comparison.originalMarkedEndPath31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
