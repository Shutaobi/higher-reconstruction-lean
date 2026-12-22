import HigherReconstruction.DiagonalBRTVOriginalSelectedAlphaHZero31
import HigherReconstruction.DiagonalBRTVSelectedCommonCohLocalization31

/-! For the actual D.free.image and its actual inclusion into the original
S, every PV alpha over this same ring is invertible in the Γ image.
No use is made of the chosen S.coh projection's PV input. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
open CategoryTheory
open D5Contact.Formal.Geometry FormalDiagonalHessian IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV
open PointRecovery PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
open FiniteQuotient
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (D : Common E M K m)
set_option maxRecDepth 4700
attribute [local instance] Common.add Common.mod Common.finite
variable {J : Type} [Fintype J] {w : P k J} {b : J → P k J}
variable (s : Fibre k R w) (h : w ∈ IsLocalRing.maximalIdeal (P k J)^2)
variable (hb : DiagonalMixed.Splits w b)

theorem actualGammaInOriginalS_uniformPV_isIso31 (hw : w ≠ 0) :
    IsIso ((D.comparison.originalGammaInSing31 D.free.image).map (selectedCohAlpha31 s h hb)) := by
  obtain ⟨a,ha⟩ := selectedHighActualGammaArrow_iso31 s h hb D.free.image
    D.free.shifts D.free.cones D.free.free hw
  have i : IsIso (D.free.image.originalGammaHZeroFunctor31.map (selectedCohAlpha31 s h hb)) :=
    D.free.image.originalGammaHZero_isIso_of_raw31 a (selectedCohAlpha31 s h hb) ha
  letI := i
  change IsIso (D.comparison.includeΓ.originalHZeroFunctor31.map
    (D.free.image.originalGammaHZeroFunctor31.map (selectedCohAlpha31 s h hb)))
  infer_instance

def actualGammaInOriginalS_uniformPVIso31 (hw : w ≠ 0) :
    (D.comparison.originalGammaInSing31 D.free.image).obj ⟨s.cokernel (point hb)⟩ ≅
      (D.comparison.originalGammaInSing31 D.free.image).obj ⟨Coh.residue R⟩ :=
  letI := D.actualGammaInOriginalS_uniformPV_isIso31 s h hb hw
  asIso ((D.comparison.originalGammaInSing31 D.free.image).map (selectedCohAlpha31 s h hb))

#print axioms actualGammaInOriginalS_uniformPV_isIso31
#print axioms actualGammaInOriginalS_uniformPVIso31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
