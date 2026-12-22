import HigherReconstruction.DiagonalBRTVCanonicalPrintedSupportHZeroMarks31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0TauForwardSquares31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0RawFoldClasses31

/-! The ordinary comparison induced by the original through route on
the actual full supports now reads the original split on both arrows.
All normalizations are the already fixed coker/PV and η components. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential) (nz : A.potential ≠ 0)
attribute [local irreducible] Source.presentation
variable (p : Fibre.ConstructedProjectiveQuartetInputs31 (k:=k) (I:=I) (R:=R)
    (F:=A.normalized.potential) (Source.presentation A e))
local notation "a₀" => Source.regular_fibre A nz
private abbrev printedChartTauHZeroFunctor31 :=
  (p.cokerRoute31 (a₀)).originalHZeroEquiv31.functor
local notation "Hτ" => printedChartTauHZeroFunctor31 e nz p
local notation "ητ" => p.cokerEta31 (a₀)
local notation "Srefc" => actualSYReferenceSingularity31 k (R:=R)
local notation "Fₛ" => canonicalPrintedSupportHZeroFunctor31 A e nz p
private abbrev printedChartHZeroSource31 := Table.OriginalHZeroObj31 A.normalized.chart.geometry.dg
private abbrev printedChartHZeroTarget31 := Table.OriginalHZeroObj31 (Srefc).supported.dg
local notation "Cₛ" => printedChartHZeroSource31 A
local notation "Dₛ" => printedChartHZeroTarget31 (k:=k) (R:=R)
private abbrev printedSupportPrimitiveSource31 : Cₛ := ⟨canonicalPrintedP0ChartLabel31 e nz p⟩
private abbrev printedSupportPointSource31 : Cₛ := ⟨A.normalized.chart.Kpoint⟩
private abbrev printedSupportPrimitiveTarget31 : Dₛ := ⟨canonicalPrintedP0SupportedLabel31 e nz⟩
private abbrev printedSupportPointTarget31 : Dₛ := ⟨Singularity.supportedResidueLabel31 (Srefc)⟩
local notation "Xₛ" => printedSupportPrimitiveSource31 e nz p
local notation "Yₛ" => printedSupportPointSource31 A
local notation "Pₛ" => printedSupportPrimitiveTarget31 e nz
local notation "Kₛ" => printedSupportPointTarget31 (k:=k) (R:=R)

private abbrev printedAmbientChartHZero31 := Table.OriginalHZeroObj31 (free A.normalized.potential).dg
local notation "C₀" => printedAmbientChartHZero31 A
local notation "D₀" => canonicalSigmaPrintedHZeroTarget31 k R
private abbrev printedSupportedIncClass31 : Pₛ ⟶ Kₛ := canonicalPrintedSupportedP0Inc31 e nz
private abbrev printedSupportedRetClass31 : Kₛ ⟶ Pₛ := canonicalPrintedSupportedP0Ret31 e nz
private abbrev printedPrimitiveAmbientTarget31 : D₀ := ⟨canonicalPrintedP0AmbientLabel31 e⟩
private abbrev printedResidueAmbientTarget31 : D₀ := ⟨(Srefc).residue⟩
local notation "iₛ" => printedSupportedIncClass31 e nz
local notation "rₛ" => printedSupportedRetClass31 e nz
local notation "P₀" => printedPrimitiveAmbientTarget31 e
local notation "K₀" => printedResidueAmbientTarget31 (k:=k) (R:=R)

theorem canonicalPrintedSupportHZeroIncSquare31 :
    (Fₛ).map (canonicalPrintedP0ChartIncClass31 e nz p) ≫
      (canonicalPrintedSupportPointIso31 e nz p).hom =
      (canonicalPrintedSupportP0Iso31 e nz p).hom ≫ iₛ := by
  let X : C₀ := ⟨frozenPrintedPrimitiveMF31 A⟩
  let Y : C₀ := ⟨point A.normalized.chart.hb⟩
  let i : X ⟶ Y := Table.degreeZero (canonicalPrintedP0RawIncCycle31 A)
  let L := ((actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 A e nz p).through nz).originalHZeroEquiv31.functor
  let G := ((ordinary A.normalized.potential).raw (Source.splitClosed A)).originalHZeroEquiv31.functor
  let E := canonicalPrintedThroughHZeroIso31 e nz p
  let u := canonicalPrintedTauP0Iso31 e nz p
  let v := canonicalPrintedTauPointIso31 e nz p
  let j : P₀ ⟶ K₀ := canonicalPrintedSupportedP0Inc31 e nz
  let f := canonicalSigmaPrintedIncClass31 A
  have hn : L.map i ≫ E.hom.app Y = E.hom.app X ≫ (Hτ).map f := by
    calc
      _ = E.hom.app X ≫ (G ⋙ (Hτ)).map i := E.hom.naturality i
      _ = _ := congrArg (fun a => E.hom.app X ≫ (Hτ).map a) (canonicalPrintedP0RawFoldIncClass31 A)
  have hj : (Hτ).map f ≫ v.hom = u.hom ≫ j := canonicalPrintedTauP0IncForwardSquare31 e nz p
  change L.map i ≫ (E.hom.app Y ≫ v.hom) = (E.hom.app X ≫ u.hom) ≫ j
  calc
    _ = (L.map i ≫ E.hom.app Y) ≫ v.hom := (Category.assoc _ _ _).symm
    _ = (E.hom.app X ≫ (Hτ).map f) ≫ v.hom := congrArg (fun a => a ≫ v.hom) hn
    _ = _ := by simp only [Category.assoc,hj]

theorem canonicalPrintedSupportHZeroRetSquare31 :
    (Fₛ).map (canonicalPrintedP0ChartRetClass31 e nz p) ≫
      (canonicalPrintedSupportP0Iso31 e nz p).hom =
      (canonicalPrintedSupportPointIso31 e nz p).hom ≫ rₛ := by
  let X : C₀ := ⟨frozenPrintedPrimitiveMF31 A⟩
  let Y : C₀ := ⟨point A.normalized.chart.hb⟩
  let r : Y ⟶ X := Table.degreeZero (canonicalPrintedP0RawRetCycle31 A)
  let L := ((actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 A e nz p).through nz).originalHZeroEquiv31.functor
  let G := ((ordinary A.normalized.potential).raw (Source.splitClosed A)).originalHZeroEquiv31.functor
  let E := canonicalPrintedThroughHZeroIso31 e nz p
  let u := canonicalPrintedTauP0Iso31 e nz p
  let v := canonicalPrintedTauPointIso31 e nz p
  let q : K₀ ⟶ P₀ := canonicalPrintedSupportedP0Ret31 e nz
  let f := canonicalSigmaPrintedRetClass31 A
  have hn : L.map r ≫ E.hom.app X = E.hom.app Y ≫ (Hτ).map f := by
    calc
      _ = E.hom.app Y ≫ (G ⋙ (Hτ)).map r := E.hom.naturality r
      _ = _ := congrArg (fun a => E.hom.app Y ≫ (Hτ).map a) (canonicalPrintedP0RawFoldRetClass31 A)
  have hq : (Hτ).map f ≫ u.hom = v.hom ≫ q := canonicalPrintedTauP0RetForwardSquare31 e nz p
  change L.map r ≫ (E.hom.app X ≫ u.hom) = (E.hom.app Y ≫ v.hom) ≫ q
  calc
    _ = (L.map r ≫ E.hom.app X) ≫ u.hom := (Category.assoc _ _ _).symm
    _ = (E.hom.app Y ≫ (Hτ).map f) ≫ u.hom := congrArg (fun a => a ≫ u.hom) hn
    _ = _ := by simp only [Category.assoc,hq]

#print axioms canonicalPrintedSupportHZeroIncSquare31
#print axioms canonicalPrintedSupportHZeroRetSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
