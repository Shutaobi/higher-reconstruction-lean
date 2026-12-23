import HigherReconstruction.HR67SameFActualModuleDirectImageFunctor
import HigherReconstruction.HR67SameFFiniteStructureCechSheafProductDifferential

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

/-- In every degree on every base open, pushing the actual differential and
then projecting reads the signed original face restrictions on its preimage. -/
theorem originalPushedCechFace_read78 (f : X ⟶ Spec R) (n : ℕ)
    (q : Intersection (nativeSameFFiniteAffineSize X) (n+1)) (W : (Spec R).Opens)
    (x : chartSections (f ⁻¹ᵁ W) (nativeSameFFiniteStructureCechSheafCochains X n)) :
    let F := nativeSameFActualModuleDirectImageFunctor f
    let faceSum : nativeSameFFiniteStructureCechSheafCochains X n ⟶
        nativeSameFFiniteStructureCechSheafFamily X (n+1) q :=
      ∑ i : Face q.val, sign q.val i.val •
        (nativeSameFFiniteStructureCechSheafProj X n (face q i) ≫
         nativeSameFFiniteCechStructureSlotRestriction X (Finset.erase_subset i.val q.val))
    ((F.map (nativeSameFFiniteStructureCechSheafDifferential X n) ≫
        F.map (nativeSameFFiniteStructureCechSheafProj X (n+1) q)).val.app (op W)).hom x =
      (faceSum.val.app (op (f ⁻¹ᵁ W))).hom x := by
  let F := nativeSameFActualModuleDirectImageFunctor f
  change (((F.map (nativeSameFFiniteStructureCechSheafDifferential X n) ≫
    F.map (nativeSameFFiniteStructureCechSheafProj X (n+1) q)).val.app (op W)).hom x) = _
  rw [← F.map_comp]
  exact (nativeSameFActualModuleDirectImageFunctor_map_app f
    (nativeSameFFiniteStructureCechSheafDifferential X n ≫
     nativeSameFFiniteStructureCechSheafProj X (n+1) q) W x).trans
    (congrArg (fun g : nativeSameFFiniteStructureCechSheafCochains X n ⟶
      nativeSameFFiniteStructureCechSheafFamily X (n+1) q =>
        (g.val.app (op (f ⁻¹ᵁ W))).hom x)
      (nativeSameFFiniteStructureCechSheafDifferential_proj X n q))

#print axioms originalPushedCechFace_read78
end HigherReconstruction.D5ActualAffine
end
