import HigherReconstruction.DiagonalBRTVOriginalSelectedBeforePVFromSquare31
import HigherReconstruction.DiagonalBRTVComparisonAtPrintedPoint31

/-! Discharge the printed-point slot without entering Models.Normalization
or Common: the original route and the independent selected square must
be supplied as data. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
open CategoryTheory
open D5Contact.Formal.Geometry FormalDiagonalHessian IsLocalRing ResidueDual.Node.Chart
open Characteristic.K.HExt.Polar BRTV
open PointRecovery PointRecovery.Morita DiagonalRight
open HigherReconstruction.Periodic (Cat)
open FiniteQuotient
variable {I k R : Type} [Field k] [CommRing R] [Algebra k R]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  {E : Equation k I R} {Y : Cat.World.{0,1} k}
  {Γ : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N], Y.O}
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def comparisonAtPrintedPointOfIndependentSquare31
    (p : Models E Y Γ) (J : ExactImage R Y.G Γ)
    (m : Morse k) (sh : Y.G.Shifts) (co : Y.G.Cones) (hR : Y.G.IsZero (Γ R))
    (O : Orlov (Source.presentation (E.split m) (E.chart m)) p.singular
      (ordinary (E.split m).normalized.potential))
    (entry : (O.forward (Source.regular_fibre (E.split m) (selectedSplitNonzeroBeforePV31 E m))).carries
      (p.singular.coh.atModule ((Source.presentation (E.split m) (E.chart m)).entryCok
        (Z2.fold (point (E.split m).normalized.chart.hb))))
      (ULift.up (Z2.fold (point (E.split m).normalized.chart.hb))))
    (eC : (p.originalGammaInSing31 J).obj (selectedAlphaCokBeforePV31 E m) ≅
      p.originalSProjection31.obj (selectedAlphaCokBeforePV31 E m))
    (eK : (p.originalGammaInSing31 J).obj (selectedAlphaResBeforePV31 R) ≅
      p.originalSProjection31.obj (selectedAlphaResBeforePV31 R))
    (square : (p.originalGammaInSing31 J).map (selectedAlphaOrdBeforePV31 E m) ≫ eK.hom =
      eC.hom ≫ p.originalSProjection31.map (selectedAlphaOrdBeforePV31 E m)) :
    Singularity.ComparisonAtPrintedPoint31 (E.split m) (E.chart m) p.singular (selectedSplitNonzeroBeforePV31 E m) :=
  ⟨O, entry, p.selectedAlphaSOld_isInvertible_beforePV31 J m sh co hR eC eK square⟩

#print axioms comparisonAtPrintedPointOfIndependentSquare31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
