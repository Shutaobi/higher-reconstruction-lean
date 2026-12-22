import HigherReconstruction.DiagonalBRTVCanonicalPrintedSupportFoldTauChartArrowImages31
import HigherReconstruction.DiagonalBRTVCanonicalPrintedP0RawFoldClasses31

/-! The fixed actual lower composite's two typed maps agree with the
already-fixed τ images of the exact printed folded class. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Characteristic.Upper Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential) (nz : A.potential ≠ 0)
attribute [local irreducible] Source.presentation
variable (p : Fibre.ConstructedProjectiveQuartetInputs31 (k:=k) (I:=I) (R:=R)
    (F:=A.normalized.potential) (Source.presentation A e))
local notation "Srefc" => actualSYReferenceSingularity31 k (R:=R)

local notation "Cₘ" => Table.OriginalHZeroObj31 (canonicalSigmaPrintedInputTable31 A)
local notation "Hτ" => canonicalPrintedSupportTauHZero31 e nz p
private abbrev supportFoldPartObj31 (A : Split k I D) :
    Table.OriginalHZeroObj31 (canonicalSigmaPrintedInputTable31 A) :=
  ⟨frozenPrintedPartLabel31 A⟩
private abbrev supportFoldWholeObj31 (A : Split k I D) :
    Table.OriginalHZeroObj31 (canonicalSigmaPrintedInputTable31 A) :=
  ⟨frozenPrintedWholeLabel31 A⟩

theorem canonicalPrintedSupportFoldTau_incMap31 :
    canonicalPrintedSupportFoldTauIncChartImage31 e nz p =
      canonicalPrintedTauP0IncImage31 e nz p := by
  let G := (Hτ)
  let X : Cₘ := supportFoldPartObj31 A
  let Y : Cₘ := supportFoldWholeObj31 A
  let i : X ⟶ Y := ordinaryRawEntryHZeroMapAt31 A.normalized.potential
    (X:=frozenPrintedPrimitiveMF31 A) (Y:=point A.normalized.chart.hb)
    (Table.degreeZero (canonicalPrintedP0RawIncCycle31 A))
  have h : i = canonicalSigmaPrintedIncClass31 A := canonicalPrintedP0RawFoldIncClass31 A
  exact congrArg (fun f : X ⟶ Y => G.map (X:=X) (Y:=Y) f) h

theorem canonicalPrintedSupportFoldTau_retMap31 :
    canonicalPrintedSupportFoldTauRetChartImage31 e nz p =
      canonicalPrintedTauP0RetImage31 e nz p := by
  let G := (Hτ)
  let X : Cₘ := supportFoldPartObj31 A
  let Y : Cₘ := supportFoldWholeObj31 A
  let q : Y ⟶ X := ordinaryRawEntryHZeroMapAt31 A.normalized.potential
    (X:=point A.normalized.chart.hb) (Y:=frozenPrintedPrimitiveMF31 A)
    (Table.degreeZero (canonicalPrintedP0RawRetCycle31 A))
  have h : q = canonicalSigmaPrintedRetClass31 A := canonicalPrintedP0RawFoldRetClass31 A
  exact congrArg (fun f : Y ⟶ X => G.map (X:=Y) (Y:=X) f) h

#print axioms canonicalPrintedSupportFoldTau_incMap31
#print axioms canonicalPrintedSupportFoldTau_retMap31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
