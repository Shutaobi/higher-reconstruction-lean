import HigherReconstruction.DiagonalBRTVGivenPerfChosenTwistLiteralBoundariesWithSameCarry21
import HigherReconstruction.DiagonalBRTVOriginalChartProbeNullAtFromSameRightLiteral21

/-! Take the exact already selected witness from the retained-carry
theorem once. The first signed boundary in its pair is at that Z;
its same hE moves it to the original probe V. The independently
printed right K′ remains the second member of the boundary pair. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
open Axis.MatrixBar.FirstJet Fibre
universe u v w
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {D : Type v} {D' : Type w} [Fintype D] [Fintype D']
variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
  [IsLocalRing R] [IsLocalRing R']
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R')

theorem actualCanonicalGivenPerf_chosenTwistOriginalProbeNullAt21
    (A : Split k I D) (B : Split k J D')
    (e : R ≃ₐ[k] Hyp A.potential) (e' : R' ≃ₐ[k] Hyp B.potential)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (L : ConstructedProjectiveQuartetInputs31 (F:=A.normalized.potential)
      (Source.presentation A e))
    (M : ConstructedProjectiveQuartetInputs31 (F:=B.normalized.potential)
      (Source.presentation B e'))
    (p : OnPerfect (S₀).supported (T₀).supported) (U₀ : Hoch.Uniform.{u,u} k) :
    let H := actualRightChartPrintedHull21 B.normalized.chart.hb
    let K₁ := actualRightChartPrintedHullPoint21 B.normalized.chart.hb
    let Q : Route B.normalized.chart.geometry H :=
      Chart.originalChartLiteralHullEntryRoute21 B.normalized.chart (Source.splitClosed B)
    ∃ (G : Route A.normalized.chart.geometry B.normalized.chart.geometry)
      (Gₗ : Route A.normalized.chart.geometry H) (qR : Route H (T₀).supported)
      (W : Potential k A.normalized.T)
      (X : (S₀).supported.Obj) (Y : (T₀).supported.Obj)
      (V : B.normalized.chart.geometry.Obj) (Z : H.Obj),
      let XW := Singularity.originalChartTwistLabel21 (A:=A) W
      p.equiv.carries (p.left.yoneda.obj X) (p.right.yoneda.obj Y) ∧
      qR.carries Z Y ∧ qR.carries K₁ (Singularity.supportedResidueLabel31 (T₀)) ∧
      G.carries XW V ∧ Gₗ.carries XW Z ∧
      ((Q.trans qR).trans qR.symm).carries V Z ∧
      Chart.literalPairCoordinateBoundaries21 B.normalized.chart Z ∧
      PointRecovery.NullAt V.val := by
  obtain ⟨G,Gₗ,qR,W,X,Y,V,Z,hPerf,hZ,hK,hGV,hGZ,hE,hB⟩ :=
    actualCanonicalGivenPerf_chosenTwistLiteralBoundariesWithSameCarry21 A B e e' nz nz' L M p U₀
  have hV : PointRecovery.NullAt V.val :=
    Chart.originalChartProbeNullAt_of_sameRightLiteralSigned21
      B.normalized.chart (Source.splitClosed B) qR V Z hE (fun i => (hB i).1)
  exact ⟨G,Gₗ,qR,W,X,Y,V,Z,hPerf,hZ,hK,hGV,hGZ,hE,hB,hV⟩

#print axioms actualCanonicalGivenPerf_chosenTwistOriginalProbeNullAt21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
