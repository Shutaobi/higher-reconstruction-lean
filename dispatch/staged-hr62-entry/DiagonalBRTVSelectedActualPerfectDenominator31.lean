import HigherReconstruction.DiagonalBRTVSelectedNativeTateResolution31
import HigherReconstruction.DiagonalBRTVSelectedCommonPerfInverse31

/-! Nonzero potential gives the *actual* chosen denominator in the
existing common second localization. The perfect-cone proof is from
the finite projective kernel resolution, before and independently of
any inverse or comparison to the chosen original singularity table. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh SYStalk.StalkBounded
open SYStalk.SelectedFirstLocalization (selectedArrow selectedAc)
open FormalDiagonalHessian DiagonalOrdinary DiagonalMixed
open PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
variable {I : Type u} [Fintype I] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

theorem selectedPerfectDenominator31_actual (hF : F ≠ 0) :
    (perfectCone31 R) (selectedArrow s h hb) := by
  change nativePerfectK31 R (chainCone31 (selectedArrow s h hb))
  rw [selectedPerfCone31_exact k s h hb]
  exact selectedNativeCone31_perfect_actual k s h hb hF

theorem selectedCommonPerf31_isIso_actual (hF : F ≠ 0) :
    IsIso ((qPerf31 R).map (selectedAc s h hb)) :=
  qPerf31_inverts_native (selectedArrow s h hb) (selectedPerfectDenominator31_actual k s h hb hF)

#print axioms selectedPerfectDenominator31_actual
#print axioms selectedCommonPerf31_isIso_actual
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
