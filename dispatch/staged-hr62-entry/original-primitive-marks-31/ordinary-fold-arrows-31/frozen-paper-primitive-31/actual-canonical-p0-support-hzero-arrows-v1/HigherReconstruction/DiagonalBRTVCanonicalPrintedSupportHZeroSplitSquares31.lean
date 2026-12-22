import HigherReconstruction.DiagonalBRTVCanonicalPrintedSupportHZeroMarks31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0TauForwardSquares31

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
local notation "Hτ" => (p.cokerRoute31 (a₀)).originalHZeroEquiv31.functor
local notation "ητ" => p.cokerEta31 (a₀)
local notation "Srefc" => actualSYReferenceSingularity31 k (R:=R)
local notation "Fₛ" => canonicalPrintedSupportHZeroFunctor31 A e nz p
local notation "Cₛ" => Table.OriginalHZeroObj31 A.normalized.chart.geometry.dg
local notation "Dₛ" => Table.OriginalHZeroObj31 (Srefc).supported.dg
local notation "Xₛ" => (⟨canonicalPrintedP0ChartLabel31 e nz p⟩ : Cₛ)
local notation "Yₛ" => (⟨A.normalized.chart.Kpoint⟩ : Cₛ)
local notation "Pₛ" => (⟨canonicalPrintedP0SupportedLabel31 e nz⟩ : Dₛ)
local notation "Kₛ" => (⟨Singularity.supportedResidueLabel31 (Srefc)⟩ : Dₛ)

local notation "C₀" => Table.OriginalHZeroObj31 (free A.normalized.potential).dg
local notation "D₀" => Table.OriginalHZeroObj31 (Srefc).model.dg
local notation "iₛ" => (show Pₛ ⟶ Kₛ from canonicalPrintedSupportedP0Inc31 e nz)
local notation "rₛ" => (show Kₛ ⟶ Pₛ from canonicalPrintedSupportedP0Ret31 e nz)
local notation "P₀" => (⟨canonicalPrintedP0AmbientLabel31 e⟩ : D₀)
local notation "K₀" => (⟨(Srefc).residue⟩ : D₀)

theorem canonicalPrintedSupportHZeroIncSquare31 :
    (Fₛ).map (canonicalPrintedP0ChartIncClass31 e nz p) ≫
      (canonicalPrintedSupportPointIso31 e nz p).hom =
      (canonicalPrintedSupportP0Iso31 e nz p).hom ≫ iₛ := by
  let X : C₀ := ⟨frozenPrintedPrimitiveMF31 A⟩
  let Y : C₀ := ⟨point A.normalized.chart.hb⟩
  let i : X ⟶ Y := Table.degreeZero (canonicalPrintedP0RawIncCycle31 A)
  let L := ((actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 A e nz p).through nz)
    .originalHZeroEquiv31.functor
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
  let L := ((actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 A e nz p).through nz)
    .originalHZeroEquiv31.functor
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
