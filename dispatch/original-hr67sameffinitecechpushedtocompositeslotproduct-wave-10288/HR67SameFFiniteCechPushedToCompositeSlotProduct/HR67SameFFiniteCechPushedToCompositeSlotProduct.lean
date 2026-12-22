import HigherReconstruction.HR67SameFFiniteStructureCechSheafProductDifferential
import HigherReconstruction.HR67SameFFiniteCechActualBaseSlotFactors

/-! Assemble the ordinary pushforward of the original Čech product
with the product of the actual composite direct-image slots
`(f ∘ j_s)_* O_{U_s}` in the very same indexing. This is the
canonical product map with its actual projections, not a new
Čech complex or an acyclicity/derived comparison. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

abbrev nativeSameFFiniteCechCompositeSlotFamily (f : X ⟶ Spec R) (n : ℕ)
    (s : Intersection (nativeSameFFiniteAffineSize X) n) : (Spec R).Modules :=
  nativeSameFFiniteCechStructureBaseSlot f s.val

def nativeSameFFiniteCechPushedToCompositeSlotProduct (f : X ⟶ Spec R) (n : ℕ) :
    (nativeSameFActualModuleDirectImageFunctor f).obj
        (nativeSameFFiniteStructureCechSheafCochains X n) ⟶
      ∏ᶜ (nativeSameFFiniteCechCompositeSlotFamily f n) :=
  Pi.lift (f := nativeSameFFiniteCechCompositeSlotFamily f n)
    (fun s =>
      (nativeSameFActualModuleDirectImageFunctor f).map
          (nativeSameFFiniteStructureCechSheafProj X n s) ≫
        (nativeSameFFiniteCechStructureBaseSlotIso f s.val).hom)

theorem nativeSameFFiniteCechPushedToCompositeSlotProduct_proj (f : X ⟶ Spec R) (n : ℕ)
    (s : Intersection (nativeSameFFiniteAffineSize X) n) :
    nativeSameFFiniteCechPushedToCompositeSlotProduct f n ≫
        Pi.π (nativeSameFFiniteCechCompositeSlotFamily f n) s =
      (nativeSameFActualModuleDirectImageFunctor f).map
          (nativeSameFFiniteStructureCechSheafProj X n s) ≫
        (nativeSameFFiniteCechStructureBaseSlotIso f s.val).hom :=
  Pi.lift_π _ s

#print axioms nativeSameFFiniteCechPushedToCompositeSlotProduct_proj
end HigherReconstruction.D5ActualAffine
end
