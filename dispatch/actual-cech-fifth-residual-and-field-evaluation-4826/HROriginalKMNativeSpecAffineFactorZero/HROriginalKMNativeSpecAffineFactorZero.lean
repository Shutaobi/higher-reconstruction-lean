import HROriginalKMAffineSpecRead

/-! If an actual affine test factors through an actual map of affine
spectra, vanishing of a section along that map is detected by the
ordinary coordinate homomorphism on the given test. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineSpecRead
universe u

theorem nativeSpecMapRead_zero_of_factor {R S T : CommRingCat.{u}} (m : R ⟶ T)
    (v : Spec T ⟶ Spec S) (s : Spec S ⟶ Spec R) (h : Spec.map m = v ≫ s) (x : R)
    (hx : (nativeSpecMapRead s).hom x = 0) : m.hom x = 0 := by
  have hm : m = nativeSpecMapRead s ≫ nativeSpecMapRead v :=
    (nativeSpecMapRead_specMap m).symm.trans
      ((congrArg (fun f : Spec T ⟶ Spec R => nativeSpecMapRead f) h).trans (nativeSpecMapRead_comp v s))
  rw [hm]
  change (nativeSpecMapRead v).hom ((nativeSpecMapRead s).hom x) = 0
  rw [hx,map_zero]

#print axioms nativeSpecMapRead_zero_of_factor
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineSpecRead
