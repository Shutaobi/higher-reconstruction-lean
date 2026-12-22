import HigherReconstruction.DiagonalBRTVSingHull

/-! The frozen marks proof consumes only the literal fold of the fixed
stabilized point and the actual pointed comparison arrow. Factor out
precisely that local trust cut without changing the given Orlov route. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u w
variable {k : Type u} [Field k] [CharZero k] {I : Type u} {J : Type w}
  [Fintype I] [DecidableEq I] [Fintype J] {R : Type u} [CommRing R]
  [Algebra k R] [IsLocalRing R]
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

/-- No normality on arbitrary Q and no hypothesis for arbitrary splits
of F. Both remaining point hypotheses concern the exact chosen table,
with the actual old projection and the literal folded primitive. -/
structure ComparisonAtPrintedPoint31 (A : Split k I J)
    (e : R ≃ₐ[k] Hyp A.potential) (S : Singularity k R) (nz : A.potential ≠ 0) where
  orlov : Orlov (Source.presentation A e) S (ordinary A.normalized.potential)
  entry : (orlov.forward (Source.regular_fibre A nz)).carries
    (S.coh.atModule ((Source.presentation A e).entryCok (Z2.fold (point A.normalized.chart.hb))))
    (ULift.up (Z2.fold (point A.normalized.chart.hb)))
  pv : S.model.dg.Invertible (S.coh.fromMap
    (M:=(Source.presentation A e).cokernel (point A.normalized.chart.hb))
    (N:=Coh.residue R)
    ((Source.presentation A e).comparison A.normalized.chart.h A.normalized.chart.hb))

namespace ComparisonAtPrintedPoint31
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential}
  {S : Singularity k R} {nz : A.potential ≠ 0}
  (q : ComparisonAtPrintedPoint31 A e S nz)

def through31 : Route (free A.normalized.potential) S.model :=
  ((ordinary A.normalized.potential).raw (Source.splitClosed A)).trans
    ((q.orlov.forward (Source.regular_fibre A nz)).symm.trans (Route.identityLeg S.model))

theorem pointCoker31 :
    (q.orlov.forward (Source.regular_fibre A nz)).carries
      (S.coh.atModule ((Source.presentation A e).cokernel (point A.normalized.chart.hb)))
      ((ordinary A.normalized.potential).includeFree.obj (point A.normalized.chart.hb)) := by
  let s := Source.presentation A e
  let V := point A.normalized.chart.hb
  obtain ⟨m⟩ := S.coh.matching (X:=s.cokernel V) (Y:=s.entryCok (Z2.fold V)) (s.isoCok V)
  exact (q.orlov.forward (Source.regular_fibre A nz)).replete
    m.rev (Table.Match.refl _ _) q.entry

theorem marks31 : q.through31.carries (point A.normalized.chart.hb) S.residue := by
  exact ⟨_, (ordinary A.normalized.potential).raw_at (Source.splitClosed A) _,
    _, q.pointCoker31, Route.identifies q.pv⟩

include q in
theorem restrict31 : Nonempty (Route A.normalized.chart.geometry S.supported) :=
  Slice.intrinsic q.through31 q.marks31

#print axioms through31
#print axioms pointCoker31
#print axioms marks31
#print axioms restrict31
end ComparisonAtPrintedPoint31

namespace Comparison
variable {A : Split k I J} {e : R ≃ₐ[k] Hyp A.potential} {S : Singularity k R}
  (u : Comparison A e S) (nz : A.potential ≠ 0)

def atPrintedPoint31 : ComparisonAtPrintedPoint31 A e S nz :=
  ⟨u.orlov, u.coker (Source.regular_fibre A nz) (Z2.fold (point A.normalized.chart.hb)),
    u.pv (parameters k I) (A.preserves_nonzero nz) A.normalized.chart.h _ A.normalized.chart.hb⟩

theorem atPrintedPoint_through31 : (u.atPrintedPoint31 nz).through31 = u.through nz := rfl

#print axioms atPrintedPoint31
#print axioms atPrintedPoint_through31
end Comparison
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
