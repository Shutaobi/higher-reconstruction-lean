import HigherReconstruction.DiagonalBRTVOneExactLocalization31
import HigherReconstruction.DiagonalBRTVOriginalProjectionCategory31
import HigherReconstruction.DiagonalBRTVSelectedCommonPerfInverse31
import HigherReconstruction.DiagonalBRTVSelectedNativeTateResolution31

/-! The original selected PV map and its inverse can be transported
from a genuine common ordinary localization. The native side inverts
it by the actual Tate proof; the old S side uses precisely its existing
PV input. We do not posit a functor from the entire native qPerf to S. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian MvPowerSeries CategoryTheory
open PointRecovery PointRecovery.Morita
open BoundedCoh BoundedQuotient SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [Fintype I] [DecidableEq I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : DiagonalMixed.Splits F b)
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def selectedCohAlpha31 :
    (⟨s.cokernel (point hb)⟩ : OriginalCohCat31 R) ⟶ ⟨Coh.residue R⟩ :=
  s.comparison h hb

abbrev selectedCohCommon31 := OneExactLocalization31 (selectedCohAlpha31 s h hb)

def selectedCohNative31 (R : Type u) [CommRing R] :
    OriginalCohCat31 R ⥤ SecondDerived31 R :=
  OriginalCohCat31.stalkFunctor31 R ⋙ qAc R ⋙ qPerf31 R

omit [DecidableEq I] in
theorem selectedCohNative_inverts31 (hF : F ≠ 0) :
    IsIso ((selectedCohNative31 R).map (selectedCohAlpha31 s h hb)) := by
  change IsIso ((qPerf31 R).map (SYStalk.SelectedFirstLocalization.selectedAc s h hb))
  have hC := selectedNativeCone31_perfect_actual k s h hb hF
  rw [← selectedCommonPerfIso31_hom k s h hb hC]
  infer_instance

omit [DecidableEq I] in
theorem selectedCohOriginal_inverts31 (S : Singularity k R) (pv : Koszul s S)
    (params : Parameters k I) (hF : F ≠ 0) :
    IsIso ((OriginalCohCat31.projectionFunctor31 S).map (selectedCohAlpha31 s h hb)) := by
  obtain ⟨z,hz,hz'⟩ := pv params hF h b hb
  exact ⟨⟨z,hz,hz'⟩⟩

def selectedCohCommonToNative31 (hF : F ≠ 0) :
    selectedCohCommon31 s h hb ⥤ SecondDerived31 R :=
  oneExactLift31 (selectedCohAlpha31 s h hb) (selectedCohNative31 R)
    (selectedCohNative_inverts31 s h hb hF)

def selectedCohCommonToOriginal31 (S : Singularity k R) (pv : Koszul s S)
    (params : Parameters k I) (hF : F ≠ 0) :
    selectedCohCommon31 s h hb ⥤ OriginalTableHZero31 S.model :=
  oneExactLift31 (selectedCohAlpha31 s h hb) (OriginalCohCat31.projectionFunctor31 S)
    (selectedCohOriginal_inverts31 s h hb S pv params hF)

omit [DecidableEq I] in
theorem selectedCohCommonToNative_inv31 (hF : F ≠ 0) :
    (selectedCohCommonToNative31 s h hb hF).map (oneExactIso31 (selectedCohAlpha31 s h hb)).inv =
      (selectedCommonPerfIso31 k s h hb (selectedNativeCone31_perfect_actual k s h hb hF)).inv :=
  oneExactLift_inv31 (selectedCohAlpha31 s h hb) (selectedCohNative31 R)
    (selectedCohNative_inverts31 s h hb hF) _
    (selectedCommonPerfIso31_hom k s h hb (selectedNativeCone31_perfect_actual k s h hb hF))

def selectedCohOriginalIso31 (S : Singularity k R) (pv : Koszul s S)
    (params : Parameters k I) (hF : F ≠ 0) :
    (OriginalCohCat31.projectionFunctor31 S).obj ⟨s.cokernel (point hb)⟩ ≅
      (OriginalCohCat31.projectionFunctor31 S).obj ⟨Coh.residue R⟩ := by
  letI := selectedCohOriginal_inverts31 s h hb S pv params hF
  exact asIso ((OriginalCohCat31.projectionFunctor31 S).map (selectedCohAlpha31 s h hb))

omit [DecidableEq I] in
theorem selectedCohCommonToOriginal_inv31 (S : Singularity k R) (pv : Koszul s S)
    (params : Parameters k I) (hF : F ≠ 0) :
    (selectedCohCommonToOriginal31 s h hb S pv params hF).map
        (oneExactIso31 (selectedCohAlpha31 s h hb)).inv =
      (selectedCohOriginalIso31 s h hb S pv params hF).inv :=
  oneExactLift_inv31 (selectedCohAlpha31 s h hb) (OriginalCohCat31.projectionFunctor31 S)
    (selectedCohOriginal_inverts31 s h hb S pv params hF) _ rfl

#print axioms selectedCohNative_inverts31
#print axioms selectedCohOriginal_inverts31
#print axioms selectedCohCommonToNative_inv31
#print axioms selectedCohCommonToOriginal_inv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
