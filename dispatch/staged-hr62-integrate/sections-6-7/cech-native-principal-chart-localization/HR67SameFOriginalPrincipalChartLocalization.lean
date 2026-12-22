import HigherReconstruction.HR67SameFOriginalPrincipalChartDenominator
import D5ActualAtlasFiniteIntersectionRingLocalization
import HigherReconstruction.HR67SameFGenericBasicOpenDetection

/-! On the actual range of an original affine chart j, cutting by the
principal open of the original base localizes the actual Γ restriction
at the original f-scalar. No old face is assumed principal, and no
ordinary or derived base change to a closed fibre is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R A : CommRingCat.{u}}

abbrev nativeSameFPrincipalChartOpen (f : X ⟶ Spec R) (U : X.Opens) (a : R) : X.Opens :=
  U ⊓ f ⁻¹ᵁ (PrimeSpectrum.basicOpen a)

theorem nativeSameFOriginalPrincipalChart_preimage (f : X ⟶ Spec R) (j : Spec A ⟶ X)
    (a : R) :
    j ⁻¹ᵁ (nativeSameFPrincipalChartOpen f j.opensRange a) =
      PrimeSpectrum.basicOpen (nativeSameFOriginalPrincipalChartCoordinate f j a) := by
  let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  let aR : Γ((Spec R), (⊤ : (Spec R).Opens)) := (Scheme.ΓSpecIso R).inv.hom a
  have hR : (Spec R).basicOpen aR = PrimeSpectrum.basicOpen a :=
    (AlgebraicGeometry.basicOpen_eq_of_affine' aR).trans
      (congrArg (fun r : R => PrimeSpectrum.basicOpen r) (e.apply_symm_apply a))
  have hc : j ⁻¹ᵁ (nativeSameFPrincipalChartOpen f j.opensRange a) =
      (j ≫ f) ⁻¹ᵁ (PrimeSpectrum.basicOpen a) := by
    ext p
    change (j.base p ∈ j.opensRange ∧ f.base (j.base p) ∈ PrimeSpectrum.basicOpen a) ↔
      f.base (j.base p) ∈ PrimeSpectrum.basicOpen a
    exact ⟨fun h => h.2, fun h => ⟨⟨p, rfl⟩, h⟩⟩
  rw [hc, ← hR, Scheme.preimage_basicOpen_top]
  exact AlgebraicGeometry.basicOpen_eq_of_affine' ((j ≫ f).appTop.hom aR)

theorem nativeSameFOriginalPrincipalChart_localizes (f : X ⟶ Spec R) (j : Spec A ⟶ X)
    [IsOpenImmersion j] (a : R) :
    let U := j.opensRange
    let W := nativeSameFPrincipalChartOpen f U a
    letI : Algebra (X.presheaf.obj (op U)) (X.presheaf.obj (op W)) :=
      (X.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op).hom.toAlgebra
    IsLocalization.Away ((nativeSameFOpenChartScalarCat f U).hom a) (X.presheaf.obj (op W)) := by
  let U := j.opensRange
  let W := nativeSameFPrincipalChartOpen f U a
  let b := nativeSameFOriginalPrincipalChartCoordinate f j a
  let h : W ≤ U := inf_le_left
  letI : Algebra (X.presheaf.obj (op U)) (X.presheaf.obj (op W)) :=
    (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  have hb : j ⁻¹ᵁ W = PrimeSpectrum.basicOpen b :=
    nativeSameFOriginalPrincipalChart_preimage f j a
  have H : IsLocalization.Away ((nativeActualChartRingIso j).inv b) (X.presheaf.obj (op W)) :=
    nativeActualPrincipalOpenRing_localizes j W b h hb
  change IsLocalization.Away ((nativeSameFOpenChartScalarCat f U).hom a) (X.presheaf.obj (op W))
  simpa only [b, nativeSameFOriginalPrincipalChartDenominator f j a] using H

#print axioms nativeSameFOriginalPrincipalChart_preimage
#print axioms nativeSameFOriginalPrincipalChart_localizes
end HigherReconstruction.D5ActualAffine
end
