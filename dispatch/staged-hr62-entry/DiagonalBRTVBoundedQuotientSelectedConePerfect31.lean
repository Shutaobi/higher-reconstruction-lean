import HigherReconstruction.DiagonalBRTVBoundedQuotientSelectedCone31
import HigherReconstruction.DiagonalBRTVNativePerfectPullback31

/-! A call site for the actual selected arrow, using perfectness of the
image of its exact cone in the native bounded coherent localization.
The parameter is not an axiom and does not assert anything for an
arbitrary K. It is unfilled here; the original singularity model and
the native presentation must be identified to import a statement
formulated only in the original model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh CategoryTheory SYStalk.StalkBounded
open SYStalk.SelectedFirstLocalization (selectedArrow selectedAc)
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight KoszulExteriorCone
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {I : Type u} [Fintype I] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
local notation "M₀" => s.cokernel (point hb)
local notation "N₀" => Coh.residue R
local notation "Kₚ" => nativePerfectK31 R

theorem selectedNativeCone31_selectedArrow :
    selectedNativeCone31 k s h hb =
      NativeCone31.cone
        (ofChain (A:=object M₀) (B:=object N₀) (selectedArrow s h hb)).val
        (ofChain (A:=object M₀) (B:=object N₀) (selectedArrow s h hb)).property := rfl

theorem selectedNativeCone31_source_cycle :
    (qAc R).map
      (show object M₀ ⟶ object N₀ from
        chainFromCycle (ordinary (s.comparison h hb)).val (ordinary (s.comparison h hb)).property) =
      selectedAc s h hb := by
  apply congrArg (fun g : object M₀ ⟶ object N₀ => (qAc R).map g)
  exact (nativeCycles (object M₀) (object N₀)).left_inv (SYStalk.StalkComplex.morphism (s.comparison h hb))

/-- Precise candidate statement of the external PV cone condition on the
literal arrow, not a premise that the native comparison is already an iso.
PV, Chern characters and HRR, Proposition 2.3.1, (2.19), concerns the
augmentation of the Koszul cokernel for a regular sequence. -/
def NativeKoszulPerfectConeInput31 (s : Fibre k R F) : Prop :=
  ∀ (_ : Parameters k I) (_ : F ≠ 0)
    (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
    (b : I → P k I) (hb : Splits F b),
    FirstDerivedPerfect31 ((qAc R).obj (selectedNativeCone31 k s h hb))

theorem selectedWordHZero31_isIso_of_nativePerfect
    (hP : FirstDerivedPerfect31 ((qAc R).obj (selectedNativeCone31 k s h hb))) :
    IsIso (show (⟨object M₀⟩ : WordHZeroObj31 k Kₚ) ⟶ (⟨object N₀⟩ : WordHZeroObj31 k Kₚ) from
      selectedWordHZero31 k Kₚ s h hb) :=
  selectedWordHZero31_isIso_of_cone k s h hb Kₚ hP

theorem selectedWordHZero31_isIso_of_PV_call
    (hnz : F ≠ 0) (pv : NativeKoszulPerfectConeInput31 k s) :
    IsIso (show (⟨object M₀⟩ : WordHZeroObj31 k Kₚ) ⟶ (⟨object N₀⟩ : WordHZeroObj31 k Kₚ) from
      selectedWordHZero31 k Kₚ s h hb) := by
  classical
  exact selectedWordHZero31_isIso_of_nativePerfect k s h hb (pv (parameters k I) hnz h b hb)

theorem selectedWordHZero31_isIso_of_projectiveRoof {P Y : BoundedCoh R}
    (hP : NativeBoundedProjective31 P) (g : P ⟶ Y) (e : selectedNativeCone31 k s h hb ⟶ Y)
    (hg : Quasi (show Chain P.cochain Y.cochain from g))
    (he : Quasi (show Chain (selectedNativeCone31 k s h hb).cochain Y.cochain from e)) :
    IsIso (show (⟨object M₀⟩ : WordHZeroObj31 k Kₚ) ⟶ (⟨object N₀⟩ : WordHZeroObj31 k Kₚ) from
      selectedWordHZero31 k Kₚ s h hb) :=
  selectedWordHZero31_isIso_of_nativePerfect k s h hb (nativePerfectK31_of_projective_roof hP g e hg he)

#print axioms selectedNativeCone31_selectedArrow
#print axioms selectedNativeCone31_source_cycle
#print axioms NativeKoszulPerfectConeInput31
#print axioms selectedWordHZero31_isIso_of_nativePerfect
#print axioms selectedWordHZero31_isIso_of_PV_call
#print axioms selectedWordHZero31_isIso_of_projectiveRoof
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
