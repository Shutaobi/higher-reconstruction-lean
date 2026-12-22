import D5ActualAtlasFiniteIntersectionRingFace
import D5ActualSectionsRestrictionOver

/-! On a true D(a) in the original affine chart, the original element
b restricts to b/1 under the actual structure-section identification.
This uses the same original chart and face, not a denominator chosen
after a ring isomorphism. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}}

theorem nativeActualPrincipalCutDenominator_reads
    (j : Spec A ⟶ X) [IsOpenImmersion j] (V : X.Opens) (a b : A)
    (hV : V ≤ j.opensRange) (preV : j ⁻¹ᵁ V = PrimeSpectrum.basicOpen a) :
    nativeActualOpenRingRestriction j.opensRange V hV ((nativeActualChartRingIso j).inv b) =
      (nativeActualPrincipalOpenRingIso j V a hV preV).inv (algebraMap A (Localization.Away a) b) := by
  let L : CommRingCat.{u} := CommRingCat.of (Localization.Away a)
  let eU := nativeActualChartRingIso j
  let eV := nativeActualPrincipalOpenRingIso j V a hV preV
  let c : L := algebraMap A L b
  apply eV.commRingCatIsoToRingEquiv.injective
  change eV.hom (nativeActualOpenRingRestriction j.opensRange V hV (eU.inv b)) = eV.hom (eV.inv c)
  have square := congrArg (fun g : X.presheaf.obj (op j.opensRange) ⟶ L => g (eU.inv b))
    (nativeActualPrincipalOpenRingIso_originalRestriction j V a hV preV)
  change eV.hom (nativeActualOpenRingRestriction j.opensRange V hV (eU.inv b)) =
    algebraMap A L (eU.hom (eU.inv b)) at square
  have ju : eU.hom (eU.inv b) = b := congrArg (fun g : A ⟶ A => g b) eU.inv_hom_id
  have jv : eV.hom (eV.inv c) = c := congrArg (fun g : L ⟶ L => g c) eV.inv_hom_id
  exact square.trans ((congrArg (algebraMap A L) ju).trans jv.symm)

#print axioms nativeActualPrincipalCutDenominator_reads
end HigherReconstruction.D5ActualAffine
end
