import HigherReconstruction.DiagonalBRTVNativeWordHZeroDoubleLocalization31
import HigherReconstruction.DiagonalBRTVBoundedQuotientSelectedCone31

/-! The inverse of the actual selected arrow in the existing double
ordinary localization maps to the explicit native p·epsilon·i class.
No fully faithful Word-to-localization comparison is required. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh SYStalk.StalkBounded
open SYStalk.SelectedFirstLocalization (selectedArrow selectedAc)
open MvPowerSeries FormalDiagonalHessian DiagonalOrdinary DiagonalMixed DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]
variable {I : Type u} [Fintype I] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)

local notation "M₀" => s.cokernel (point hb)
local notation "N₀" => Coh.residue R
local notation "Kₚ" => nativePerfectK31 R
local notation "P₀" => (qPerf31 R).obj ((qAc R).obj (object M₀))
local notation "P₁" => (qPerf31 R).obj ((qAc R).obj (object N₀))
local notation "C₀" => (⟨object M₀⟩ : WordHZeroObj31 k Kₚ)
local notation "C₁" => (⟨object N₀⟩ : WordHZeroObj31 k Kₚ)

theorem selectedPerfCone31_exact :
    chainCone31 (selectedArrow s h hb) = selectedNativeCone31 k s h hb := rfl

def selectedCommonPerfIso31 (hc : Kₚ (selectedNativeCone31 k s h hb)) : P₀ ≅ P₁ := by
  have hg : (perfectCone31 R) (selectedArrow s h hb) := by
    change Kₚ (chainCone31 (selectedArrow s h hb))
    rw [selectedPerfCone31_exact k s h hb]
    exact hc
  letI : IsIso ((qPerf31 R).map (selectedAc s h hb)) := qPerf31_inverts_native (selectedArrow s h hb) hg
  exact asIso ((qPerf31 R).map (selectedAc s h hb))

theorem selectedCommonPerfIso31_hom (hc : Kₚ (selectedNativeCone31 k s h hb)) :
    (selectedCommonPerfIso31 k s h hb hc).hom = (qPerf31 R).map (selectedAc s h hb) := rfl

theorem selectedCommonPerfIso31_native_hom (hc : Kₚ (selectedNativeCone31 k s h hb)) :
    (wordImageAfterPerf31 k).map (selectedCommonPerfIso31 k s h hb hc).hom =
      (selectedWordHZeroIso31 k s h hb Kₚ hc).hom :=
  (wordImageAfterPerf_selected31 k s h hb).trans (selectedWordHZeroIso31_hom k s h hb Kₚ hc).symm

theorem selectedCommonPerfIso31_native_inv (hc : Kₚ (selectedNativeCone31 k s h hb)) :
    (wordImageAfterPerf31 k).map (selectedCommonPerfIso31 k s h hb hc).inv =
      (selectedWordHZeroIso31 k s h hb Kₚ hc).inv := by
  let E : C₀ ≅ C₁ := (wordImageAfterPerf31 k).mapIso (selectedCommonPerfIso31 k s h hb hc)
  let N : C₀ ≅ C₁ := selectedWordHZeroIso31 k s h hb Kₚ hc
  have hE : E.hom=N.hom := selectedCommonPerfIso31_native_hom k s h hb hc
  have he : E.inv ≫ N.hom = 𝟙 C₁ := by rw [← hE,E.inv_hom_id]
  change E.inv=N.inv
  calc
    E.inv = E.inv ≫ (𝟙 C₀) := (CategoryTheory.Category.comp_id _).symm
    _ = E.inv ≫ (N.hom ≫ N.inv) := congrArg (fun z : C₀ ⟶ C₀ => E.inv ≫ z) N.hom_inv_id.symm
    _ = (E.inv ≫ N.hom) ≫ N.inv := (CategoryTheory.Category.assoc _ _ _).symm
    _ = N.inv := by rw [he,CategoryTheory.Category.id_comp]

theorem selectedCommonPerfIso31_native_inv_explicit (hc : Kₚ (selectedNativeCone31 k s h hb)) :
    (wordImageAfterPerf31 k).map (selectedCommonPerfIso31 k s h hb hc).inv =
      nativeConeInverseClass31 k Kₚ (A:=object M₀) (B:=object N₀)
        (ordinary (s.comparison h hb)).val (ordinary (s.comparison h hb)).property hc :=
  selectedCommonPerfIso31_native_inv k s h hb hc

#print axioms selectedPerfCone31_exact
#print axioms selectedCommonPerfIso31
#print axioms selectedCommonPerfIso31_native_hom
#print axioms selectedCommonPerfIso31_native_inv_explicit
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
