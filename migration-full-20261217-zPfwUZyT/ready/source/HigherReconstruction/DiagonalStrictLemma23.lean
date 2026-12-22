import HigherReconstruction.DiagonalStrictMatrix
import HigherReconstruction.HHBarCharLemma23

/-!
# Lemma 2.3 transferred to the full End(K) by the given dg inclusion

Points are read in H(End(K)), with the original matrix coordinates, not
transported through a guessed algebra isomorphism. The commuting lifts are the
images of the explicit arity-zero coderivations on the adapted subalgebra.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ} (ad : Adapted T b)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
variable (hb : Splits F b) (h : F ∈ IsLocalRing.maximalIdeal (P k I) ^ 2)
    (hm : Flow.Maximal T F)

theorem same_image (x : H (ordinaryK b) (p+1)) :
    (∃ z, pointIso (noOmission b) p ((fullSource b).bar.chi p z) = x) ↔
    (∃ z, pointIso ad p ((source ad).bar.chi p z) = x) := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨w,rfl⟩ := ((comparison ad).equiv p).surjective z
    exact ⟨w,(chi_comparison ad w).symm.trans hz⟩
  · rintro ⟨w,hw⟩
    exact ⟨_,(chi_comparison ad w).trans hw⟩

include ad hb h hm in
theorem full_image (x : cycles (ordinaryK b) (p+1)) :
    (∃ z, pointIso (noOmission b) p ((fullSource b).bar.chi p z) =
      cls (ordinaryK b) (p+1) x) ↔ small k I x.val.val ∈ central k T :=
  (same_image ad _).trans (barCriterion ad hb h hm x)

def fullSection {u : End k I} (hu : u ∈ central k T) (hw : wt (p+1) u) :=
  (comparison ad).equiv p ((source ad).bar.cls p (sectionCycle ad hu hw))

theorem full_section_value {u : End k I} (hu : u ∈ central k T) (hw : wt (p+1) u) :
    pointIso (noOmission b) p ((fullSource b).bar.chi p (fullSection ad hu hw)) =
      cls (ordinaryK b) (p+1) (pointCycle ad ((source ad).bar.empty p (sectionCycle ad hu hw))) :=
  chi_comparison ad _

theorem full_section_bracket {u v : End k I} (hu : u ∈ central k T) (hw : wt (p+1) u)
    (hv : v ∈ central k T) (hg : wt (q+1) v) :
    (fullSource b).bar.bracket p q (fullSection ad hu hw) (fullSection ad hv hg) = 0 := by
  rw [fullSection,fullSection,← bracket_comparison,section_bracket,map_zero]

include ad hb h hm in
theorem lemma23_full :
    (∀ p (x : cycles (ordinaryK b) (p+1)),
      (∃ z, pointIso (noOmission b) p ((fullSource b).bar.chi p z) =
        cls (ordinaryK b) (p+1) x) ↔ small k I x.val.val ∈ central k T) ∧
    (∀ p q (x : (fullSource b).bar.HH p) (y : (fullSource b).bar.HH q),
      (fullSource b).bar.chi p x = 0 → (fullSource b).bar.chi q y = 0 →
      (fullSource b).bar.chi (p+q) ((fullSource b).bar.bracket p q x y) = 0) ∧
    (∀ p q (u v : End k I) (hu : u ∈ central k T) (hw : wt (p+1) u)
      (hv : v ∈ central k T) (hg : wt (q+1) v),
      (fullSource b).bar.bracket p q (fullSection ad hu hw) (fullSection ad hv hg) = 0) :=
  ⟨fun _ => full_image ad hb h hm,fun _ _ _ _ => (fullSource b).bar.kernel_closed,
    fun _ _ _ _ hu hw hv hg => full_section_bracket ad hu hw hv hg⟩

#print axioms same_image
#print axioms full_image
#print axioms full_section_value
#print axioms full_section_bracket
#print axioms lemma23_full
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
