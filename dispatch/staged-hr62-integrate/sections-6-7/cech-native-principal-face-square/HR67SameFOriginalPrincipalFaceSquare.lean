import HigherReconstruction.HR67SameFOriginalOpenChartToBase

/-! The four maps of an original face restricted to a principal open
of the same base. The square is the actual presheaf restriction square;
the denominator is the original f-scalar on either end. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}

theorem nativeSameFOriginalPrincipalFace_square (f : X ⟶ Spec R) (U V : X.Opens)
    (h : V ≤ U) (a : R) :
    let W := f ⁻¹ᵁ (PrimeSpectrum.basicOpen a)
    let U' := U ⊓ W
    let V' := V ⊓ W
    X.presheaf.map (homOfLE (inf_le_left : U' ≤ U)).op ≫
        X.presheaf.map (homOfLE (inf_le_inf h le_rfl : V' ≤ U')).op =
      X.presheaf.map (homOfLE h).op ≫
        X.presheaf.map (homOfLE (inf_le_left : V' ≤ V)).op := by
  let W := f ⁻¹ᵁ (PrimeSpectrum.basicOpen a)
  let U' := U ⊓ W
  let V' := V ⊓ W
  let p : op U ⟶ op U' := (homOfLE (inf_le_left : U' ≤ U)).op
  let q : op U' ⟶ op V' := (homOfLE (inf_le_inf h le_rfl : V' ≤ U')).op
  let r : op U ⟶ op V := (homOfLE h).op
  let s : op V ⟶ op V' := (homOfLE (inf_le_left : V' ≤ V)).op
  have eq : p ≫ q = r ≫ s := Subsingleton.elim _ _
  change X.presheaf.map p ≫ X.presheaf.map q = X.presheaf.map r ≫ X.presheaf.map s
  calc
    _ = X.presheaf.map (p ≫ q) := (X.presheaf.map_comp p q).symm
    _ = X.presheaf.map (r ≫ s) := congrArg (fun t : op U ⟶ op V' => X.presheaf.map t) eq
    _ = _ := X.presheaf.map_comp r s

theorem nativeSameFOriginalPrincipalFace_denominator (f : X ⟶ Spec R) (U V : X.Opens)
    (h : V ≤ U) (a : R) :
    (X.presheaf.map (homOfLE h).op).hom ((nativeSameFOpenChartScalarCat f U).hom a) =
      (nativeSameFOpenChartScalarCat f V).hom a := by
  rw [nativeSameFOpenChartScalarCat_hom f U, nativeSameFOpenChartScalarCat_hom f V]
  exact nativeActualOpenBaseScalar_face (nativeActualContractionGammaHom f) U V h a

#print axioms nativeSameFOriginalPrincipalFace_square
#print axioms nativeSameFOriginalPrincipalFace_denominator
end HigherReconstruction.D5ActualAffine
end
