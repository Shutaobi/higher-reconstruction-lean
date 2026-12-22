import D5ActualPrincipalCutRingLocalization
import D5ActualChartFreeRetractLocalization
import D5ActualSectionProductOverLocalization

/-! On a genuine subordinate principal chart, a real local free split
of the same T supplies the module localization for the actual principal
cut, at the image of the original source denominator. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {A : CommRingCat.{u}}

theorem nativeActualPrincipalCut_sections_localizeAtOriginal
    (j : Spec A ⟶ X) [IsOpenImmersion j] (T : X.Modules) (V W : X.Opens)
    (a b : A) (hV : V ≤ j.opensRange) (preV : j ⁻¹ᵁ V = PrimeSpectrum.basicOpen a)
    (preW : j ⁻¹ᵁ W = PrimeSpectrum.basicOpen b)
    {I : Type v} [Fintype I] [DecidableEq I] (P : NativeActualChartFreeRetract T V I) :
    NativeActualSectionFaceLocalizesAtOriginal j.opensRange V (W ⊓ V) hV inf_le_right T
      (Submonoid.powers ((nativeActualChartRingIso j).inv b)) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op j.opensRange)
  let D : CommRingCat.{u} := X.presheaf.obj (op V)
  letI : Algebra R D := (nativeActualOpenRingRestriction j.opensRange V hV).toAlgebra
  letI : Module D (chartSections (W ⊓ V) T) := nativeActualSectionModule V (W ⊓ V) inf_le_right T
  let S := Algebra.algebraMapSubmonoid D (Submonoid.powers ((nativeActualChartRingIso j).inv b))
  change IsLocalizedModule S
    (show chartSections V T →ₗ[D] chartSections (W ⊓ V) T from
      nativeActualSectionsRestriction V (W ⊓ V) inf_le_right T)
  exact nativeActualChartFreeRetract_localized P (W ⊓ V) inf_le_right S
    (nativeActualPrincipalCut_ring_localizesAtOriginal j V W a b hV preV preW)

#print axioms nativeActualPrincipalCut_sections_localizeAtOriginal
end HigherReconstruction.D5ActualAffine
end
