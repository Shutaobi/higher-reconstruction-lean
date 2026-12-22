import HigherReconstruction.DiagonalBRTVSelectedHighActualGammaIso31
import HigherReconstruction.DiagonalBRTVExactGammaHZeroIso31
import HigherReconstruction.DiagonalBRTVActualGammaProjectionCoherence31

/-! The native selected Gamma inverse before making any Normalization
or choosing any PV comparison on the old singularity table. -/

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

abbrev selectedAlphaCokBeforePV31 (E : Equation k I R) (m : Morse k) : OriginalCohCat31 R :=
  ⟨(Source.presentation (E.split m) (E.chart m)).cokernel
    (point (E.split m).normalized.chart.hb)⟩

abbrev selectedAlphaResBeforePV31 (R : Type) [CommRing R] [IsLocalRing R] : OriginalCohCat31 R :=
  ⟨Coh.residue R⟩

abbrev selectedAlphaOrdBeforePV31 (E : Equation k I R) (m : Morse k) :
    selectedAlphaCokBeforePV31 E m ⟶ selectedAlphaResBeforePV31 R :=
  (Source.presentation (E.split m) (E.chart m)).comparison
    (E.split m).normalized.chart.h (E.split m).normalized.chart.hb

/-- Nonzero transports across the given original Morse move; no
comparison record or PV artifact occurs in this premise. -/
omit [CharZero k] [IsLocalRing R] in
theorem selectedSplitNonzeroBeforePV31 (E : Equation k I R) (m : Morse k) :
    (E.split m).potential ≠ 0 := by
  rw [← E.moved m]
  intro h
  exact E.nz ((E.move m).injective (h.trans (map_zero (E.move m)).symm))

theorem selectedAlphaGamma_isIso_beforePV31 (p : Models E Y Γ) (J : ExactImage R Y.G Γ)
    (m : Morse k) (sh : Y.G.Shifts) (co : Y.G.Cones) (hR : Y.G.IsZero (Γ R)) :
    IsIso ((p.originalGammaInSing31 J).map (selectedAlphaOrdBeforePV31 E m)) := by
  let s := Source.presentation (E.split m) (E.chart m)
  let h := (E.split m).normalized.chart.h
  let hb := (E.split m).normalized.chart.hb
  have hF := (E.split m).preserves_nonzero (selectedSplitNonzeroBeforePV31 E m)
  obtain ⟨a,ha⟩ := selectedHighActualGammaArrow_iso31 s h hb J sh co hR hF
  letI : IsIso (J.originalGammaHZeroFunctor31.map (selectedAlphaOrdBeforePV31 E m)) :=
    J.originalGammaHZero_isIso_of_raw31 a (selectedAlphaOrdBeforePV31 E m) ha
  change IsIso (p.includeΓ.originalHZeroFunctor31.map
    (J.originalGammaHZeroFunctor31.map (selectedAlphaOrdBeforePV31 E m)))
  infer_instance

#print axioms selectedAlphaCokBeforePV31
#print axioms selectedAlphaOrdBeforePV31
#print axioms selectedSplitNonzeroBeforePV31
#print axioms selectedAlphaGamma_isIso_beforePV31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Models
end
