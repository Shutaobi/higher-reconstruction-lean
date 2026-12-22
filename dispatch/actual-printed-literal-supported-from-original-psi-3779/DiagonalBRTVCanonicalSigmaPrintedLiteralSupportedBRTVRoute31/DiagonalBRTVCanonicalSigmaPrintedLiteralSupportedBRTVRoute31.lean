import HigherReconstruction.DiagonalBRTVActualSYBRTVInverseCokerLaw31
import HigherReconstruction.DiagonalBRTVActualSYCokerDGRoutePresentation31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedLiteralNativeMatches31
import HigherReconstruction.DiagonalBRTVSliceAllCarriage31

/-! A given actual BRTV-direction dg comparison with the exact
cokernel normalization carries the reference residue to the same
canonical literal residue. Restrict its actual Hom tables to the two
intrinsic supports. No comparison between the two charts is assumed
to match residues. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita Axis.MatrixBar.FirstJet SYStalk.OmegaCup31
universe u v
variable {k I R : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {A : Split k I D} (e : R ≃ₐ[k] Hyp A.potential) (nz : A.potential ≠ 0)
variable (hEquiv : (canonicalSigmaPrintedFunctor31 e nz).IsEquivalence)
variable (ψ : actualSYBRTVInverseDGRoute31 k A.normalized.potential R)
variable (hψ : actualSYBRTVInverseCokerLaw31 k (Source.presentation A e)
  (Source.regular_fibre A nz) ψ)
set_option maxRecDepth 4700

include hψ in
theorem canonicalSigmaPrintedLiteralBRTVCarriesResidue31 :
    ψ.carries (actualSYReferenceSingularity31 k (R:=R)).residue
      (canonicalSigmaPrintedLiteralSingularity31 e nz hEquiv).residue := by
  let s := Source.presentation A e
  let a := Source.regular_fibre A nz
  have hp : ψ.carries (actualSYReferenceSingularity31 k (R:=R)).residue
      (frozenPrintedWholeLabel31 A) :=
    actualSYCokerDGRoute_carriesPrintedPoint31 k s a ψ.symm
      (actualSYBRTVNormalizationFromInverseCoker31 k s a ψ hψ)
      (A.preserves_nonzero nz) A.normalized.chart.h A.normalized.chart.hb
  exact ψ.replete (Table.Match.refl _ _) (canonicalSigmaPrintedLiteralPointMatch31 e nz hEquiv) hp

def canonicalSigmaPrintedLiteralSupportedBRTVRoute31 :
    Route (actualSYReferenceSingularity31 k (R:=R)).supported
      (canonicalSigmaPrintedLiteralSingularity31 e nz hEquiv).supported :=
  (ψ.onHullCarryingAll31 (canonicalSigmaPrintedLiteralBRTVCarriesResidue31 e nz hEquiv ψ hψ)).choose

theorem canonicalSigmaPrintedLiteralSupportedBRTVRoute_carries31
    (X : (actualSYReferenceSingularity31 k (R:=R)).supported.Obj)
    (Y : (canonicalSigmaPrintedLiteralSingularity31 e nz hEquiv).supported.Obj)
    (hXY : ψ.carries X.val Y.val) :
    (canonicalSigmaPrintedLiteralSupportedBRTVRoute31 e nz hEquiv ψ hψ).carries X Y :=
  (ψ.onHullCarryingAll31 (canonicalSigmaPrintedLiteralBRTVCarriesResidue31 e nz hEquiv ψ hψ)).choose_spec X Y hXY

#print axioms canonicalSigmaPrintedLiteralBRTVCarriesResidue31
#print axioms canonicalSigmaPrintedLiteralSupportedBRTVRoute31
#print axioms canonicalSigmaPrintedLiteralSupportedBRTVRoute_carries31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
