import HigherReconstruction.DiagonalBRTVChartSameTwistSupportRoute21
import HigherReconstruction.DiagonalBRTVActualSYCanonicalConstructedProjectiveSupport31
import HigherReconstruction.DiagonalBRTVGivenPerfFiniteGeneratorWitness21

/-! Use the same given enhanced Perf comparison on the actual
twisted left label, after preserving both source marks on one route.
The transported right label is chosen by the original Yoneda route,
not by requiring it to equal the image of the untwisted point. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian PointRecovery.Morita
open Axis.MatrixBar.FirstJet Fibre
universe u v w
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {D : Type v} {D' : Type w} [Fintype D] [Fintype D']
variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
  [IsLocalRing R] [IsLocalRing R']
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R')

theorem actualCanonicalGivenPerf_twistedChartImage21
    (A : Split k I D) (B : Split k J D')
    (e : R ≃ₐ[k] Hyp A.potential) (e' : R' ≃ₐ[k] Hyp B.potential)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (L : ConstructedProjectiveQuartetInputs31 (F:=A.normalized.potential)
      (Source.presentation A e))
    (M : ConstructedProjectiveQuartetInputs31 (F:=B.normalized.potential)
      (Source.presentation B e'))
    (p : OnPerfect (S₀).supported (T₀).supported) (W : Potential k A.normalized.T) :
    ∃ (q : Route A.normalized.chart.geometry (S₀).supported)
      (X : (S₀).supported.Obj) (Y : (T₀).supported.Obj),
      q.carries A.normalized.chart.Kpoint (Singularity.supportedResidueLabel31 (S₀)) ∧
      q.carries (Singularity.originalChartTwistLabel21 (A:=A) W) X ∧
      p.equiv.carries (p.left.yoneda.obj X) (p.right.yoneda.obj Y) := by
  let U := actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 A e nz L
  let V := actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 B e' nz' M
  obtain ⟨q,X,hK,hW,_⟩ := U.restrict_carries_chart_point_and_twist21 nz W
  let hd := V.eligible nz'
  obtain ⟨Z,hZ⟩ := p.equiv.total.1 (p.left.yoneda.obj X)
  obtain ⟨Y,⟨m⟩⟩ := (p.right.collapse hd.1 hd.2).dense Z
  have hm : p.right.model.dg.Match (p.right.yoneda.obj Y) Z := m
  exact ⟨q,X,Y,hK,hW,p.equiv.replete (Table.Match.refl _ _) hm.rev hZ⟩

#print axioms actualCanonicalGivenPerf_twistedChartImage21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
