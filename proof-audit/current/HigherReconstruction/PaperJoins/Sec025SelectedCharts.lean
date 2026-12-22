import HigherReconstruction.DiagonalBRTVGivenPerfChosenTwistLiteralBoundariesWithSameCarry21

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary PointRecovery.Morita
open PointRecovery.Morita.Hoch
universe u
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {b : I → P k I} {T : Finset I} {b' : J → P k J} {U : Finset J}

theorem chosenRawPairAxisTwist21 (C : Chart T b) (C' : Chart U b')
    (Pₛ : Panels.{u,u,u+1} k) (rawA : C.RawKeller Pₛ) (rawB : C'.RawKeller Pₛ)
    (G : Route C.geometry C'.geometry) :
    ∃ W : Potential k T, ∀ i : J,
      (G.center (C'.acting (P₀:=C'.thick) i)).val
        (⟨C.twist W,C.contains C.supported W⟩ : C.geometry.Obj) = 0 := by
  let A := rawA.keller
  let B := rawB.keller
  have e := C.onGenerators_natural C' A.point B.point (Pₛ.large.trace G)
  exact C.chosen_simultaneous C' e A.natural B.natural

#print axioms chosenRawPairAxisTwist21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
open Axis.MatrixBar.FirstJet Fibre
open PointRecovery.Morita.Hoch
universe u v w
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {D : Type v} {D' : Type w} [Fintype D] [Fintype D']
variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
  [IsLocalRing R] [IsLocalRing R']
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R')

theorem actualCanonicalGivenPerf_chosenTwistLiteralBoundariesWithSameCarryOfPair21
    (A : Split k I D) (B : Split k J D')
    (e : R ≃ₐ[k] Hyp A.potential) (e' : R' ≃ₐ[k] Hyp B.potential)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (L : ConstructedProjectiveQuartetInputs31 (F:=A.normalized.potential)
      (Source.presentation A e))
    (M : ConstructedProjectiveQuartetInputs31 (F:=B.normalized.potential)
      (Source.presentation B e'))
    (p : OnPerfect (S₀).supported (T₀).supported) (Pₛ : Panels.{u,u,u+1} k)
    (rawA : A.normalized.chart.RawKeller Pₛ) (rawB : B.normalized.chart.RawKeller Pₛ) :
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
      Chart.literalPairCoordinateBoundaries21 B.normalized.chart Z := by
  let N : Hoch.Model (literalTargetCoordinateTable21 B.normalized.chart.F) :=
    Pₛ.large.atCat (ordinary B.normalized.potential).model
  obtain ⟨qL,qR,G,Gₗ,_,hK,_,hCenter,hCoord,hAll⟩ :=
    actualCanonicalGivenPerf_fixedChartLiteralCoordinateRoutes21 A B e e' nz nz' L M p N
  obtain ⟨W,hZero⟩ := Chart.chosenRawPairAxisTwist21 A.normalized.chart B.normalized.chart Pₛ rawA rawB G
  obtain ⟨X,Y,V,Z,_,hPerf,hZ,hGV,hGZ,hE⟩ := hAll W
  refine ⟨G,Gₗ,qR,W,X,Y,V,Z,hPerf,hZ,hK,hGV,hGZ,?_⟩
  refine Chart.retainSelectedLiteralBoundaryCarry21
    B.normalized.chart (Source.splitClosed B) qR V Z hE ?_
  intro i
  let XW := Singularity.originalChartTwistLabel21 (A:=A) W
  let c := literalPrintedCoordinateHullCenter21 N B.normalized.chart.hb i
  have he : G.center (B.normalized.chart.acting (P₀:=B.normalized.chart.thick) i) = Gₗ.center c := by
    rw [← hCoord i]
    exact hCenter c
  have hs : (Gₗ.center c).val XW = 0 :=
    (congrArg (fun z : A.normalized.chart.geometry.dg.Center => z.val XW) he).symm.trans (hZero i)
  have ht : c.val Z = 0 := (Gₗ.center_zero c hGZ).mp hs
  exact ⟨(literalTargetCoordinateCenter_zero_iff21 N i Z.val).mp ht,
    literalTargetCoordinatePrintedFold_boundary21 B.normalized.chart.hb i⟩

#print axioms actualCanonicalGivenPerf_chosenTwistLiteralBoundariesWithSameCarryOfPair21

theorem actualCanonicalGivenPerf_chosenTwistLiteralBoundariesPairRetro21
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
      Chart.literalPairCoordinateBoundaries21 B.normalized.chart Z := by
  exact actualCanonicalGivenPerf_chosenTwistLiteralBoundariesWithSameCarryOfPair21 A B e e' nz nz' L M p U₀.panels
    (A.normalized.chart.rawOf U₀) (B.normalized.chart.rawOf U₀)

#print axioms actualCanonicalGivenPerf_chosenTwistLiteralBoundariesPairRetro21
#check @actualCanonicalGivenPerf_chosenTwistLiteralBoundariesWithSameCarryOfPair21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
