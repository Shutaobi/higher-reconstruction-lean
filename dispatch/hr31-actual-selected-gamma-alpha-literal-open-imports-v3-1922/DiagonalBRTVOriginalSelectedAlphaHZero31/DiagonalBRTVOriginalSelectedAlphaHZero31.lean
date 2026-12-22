import HigherReconstruction.DiagonalBRTVSelectedHighActualGammaIso31
import HigherReconstruction.DiagonalBRTVExactGammaHZeroIso31
import HigherReconstruction.DiagonalBRTVOriginalLiteralAlphaMatch31
import HigherReconstruction.DiagonalBRTVActualGammaProjectionCoherence31
import HigherReconstruction.DiagonalBRTVCommonMarkedOrlovProjection31

/-! Both existing realizations invert the very same selected ordinary
map to the residue. The Γ inverse comes by actual finite syzygies and
ExactImage.seq; the old S inverse is the actual published PV mark. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
open CategoryTheory
open D5Contact.Formal.Geometry FormalDiagonalHessian IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV
open PointRecovery PointRecovery.Morita DiagonalRight
open HigherReconstruction.Periodic (Cat)
open FiniteQuotient
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (D : Common E M K m)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
attribute [local instance] Common.add Common.mod Common.finite
private abbrev selectedAlphaGammaFunctor31 (D : Common E M K m) :=
  D.comparison.originalGammaInSing31 D.free.image
private abbrev selectedAlphaSFunctor31 (D : Common E M K m) :=
  D.comparison.originalSProjection31
local notation "𝒢" => selectedAlphaGammaFunctor31 D
local notation "𝒬" => selectedAlphaSFunctor31 D

abbrev actualSelectedAlphaCoker31 (E : Equation k I R) (m : Morse k) : OriginalCohCat31 R :=
  ⟨(BRTV.Source.presentation (E.split m) (E.chart m)).cokernel
    (point (E.split m).normalized.chart.hb)⟩

abbrev actualSelectedAlphaResidue31 (R : Type) [CommRing R] [IsLocalRing R] :
    OriginalCohCat31 R := ⟨Coh.residue R⟩

abbrev actualSelectedAlphaOrdinary31 (E : Equation k I R) (m : Morse k) :
    actualSelectedAlphaCoker31 E m ⟶ actualSelectedAlphaResidue31 R :=
  (BRTV.Source.presentation (E.split m) (E.chart m)).comparison
    (E.split m).normalized.chart.h (E.split m).normalized.chart.hb

theorem actualSelectedAlphaGamma_isIso31 :
    IsIso ((𝒢).map (actualSelectedAlphaOrdinary31 E m)) := by
  let s := BRTV.Source.presentation (E.split m) (E.chart m)
  let h := (E.split m).normalized.chart.h
  let hb := (E.split m).normalized.chart.hb
  have hF := (E.split m).preserves_nonzero (E.split_nz m)
  obtain ⟨e,he⟩ := selectedHighActualGammaArrow_iso31 s h hb D.free.image
    D.free.shifts D.free.cones D.free.free hF
  have hIso : IsIso (D.free.image.originalGammaHZeroFunctor31.map
      (actualSelectedAlphaOrdinary31 E m)) :=
    D.free.image.originalGammaHZero_isIso_of_raw31 e (actualSelectedAlphaOrdinary31 E m) he
  letI := hIso
  change IsIso (D.comparison.includeΓ.originalHZeroFunctor31.map
    (D.free.image.originalGammaHZeroFunctor31.map (actualSelectedAlphaOrdinary31 E m)))
  infer_instance

def actualSelectedAlphaGammaIso31 :
    (𝒢).obj (actualSelectedAlphaCoker31 E m) ≅ (𝒢).obj (actualSelectedAlphaResidue31 R) := by
  letI := D.actualSelectedAlphaGamma_isIso31
  exact asIso ((𝒢).map (actualSelectedAlphaOrdinary31 E m))

theorem actualSelectedAlphaGammaIso31_hom :
    D.actualSelectedAlphaGammaIso31.hom = (𝒢).map (actualSelectedAlphaOrdinary31 E m) := rfl

def actualSelectedAlphaSIso31 :
    (𝒬).obj (actualSelectedAlphaCoker31 E m) ≅ (𝒬).obj (actualSelectedAlphaResidue31 R) :=
  Table.originalHZeroMatchIso31 D.comparison.singular.model.dg
    (D.marked.rawOriginalLiteralAlphaMatch31 (E.split_nz m))

theorem actualSelectedAlphaSIso31_hom :
    D.actualSelectedAlphaSIso31.hom = (𝒬).map (actualSelectedAlphaOrdinary31 E m) :=
  D.marked.rawOriginalLiteralAlphaMatch31_read (E.split_nz m)

#print axioms actualSelectedAlphaGamma_isIso31
#print axioms actualSelectedAlphaGammaIso31_hom
#print axioms actualSelectedAlphaSIso31_hom
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
