import HigherReconstruction.HR67SameFFiniteCechStructureSlotComposition
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-! Categorical products and the literal signed restriction in the
native module-sheaf category of the same X. The slot family is the
same Fin-indexed family of open direct images, not a Γ complex. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable (X : Scheme.{u}) [CompactSpace X] (n : ℕ)

abbrev nativeSameFFiniteStructureCechSheafFamily
    (s : Intersection (nativeSameFFiniteAffineSize X) n) : X.Modules :=
  nativeSameFFiniteCechStructureSlot X s.val

def nativeSameFFiniteStructureCechSheafCochains : X.Modules :=
  ∏ᶜ (nativeSameFFiniteStructureCechSheafFamily X n)

def nativeSameFFiniteStructureCechSheafProj
    (s : Intersection (nativeSameFFiniteAffineSize X) n) :
    nativeSameFFiniteStructureCechSheafCochains X n ⟶
      nativeSameFFiniteStructureCechSheafFamily X n s :=
  Pi.π (nativeSameFFiniteStructureCechSheafFamily X n) s

theorem nativeSameFFiniteStructureCechSheafProj_change
    {s t : Intersection (nativeSameFFiniteAffineSize X) n} (e : s = t) :
    nativeSameFFiniteStructureCechSheafProj X n s ≫
        eqToHom (congrArg (nativeSameFFiniteStructureCechSheafFamily X n) e) =
      nativeSameFFiniteStructureCechSheafProj X n t := by
  subst t
  simp

def nativeSameFFiniteStructureCechSheafDifferential :
    nativeSameFFiniteStructureCechSheafCochains X n ⟶
      nativeSameFFiniteStructureCechSheafCochains X (n+1) :=
  Pi.lift (f := nativeSameFFiniteStructureCechSheafFamily X (n+1))
    (fun q => ∑ i : Face q.val, sign q.val i.val •
      (nativeSameFFiniteStructureCechSheafProj X n (face q i) ≫
        nativeSameFFiniteCechStructureSlotRestriction X (Finset.erase_subset i.val q.val)))

theorem nativeSameFFiniteStructureCechSheafDifferential_proj
    (q : Intersection (nativeSameFFiniteAffineSize X) (n+1)) :
    nativeSameFFiniteStructureCechSheafDifferential X n ≫
        nativeSameFFiniteStructureCechSheafProj X (n+1) q =
      ∑ i : Face q.val, sign q.val i.val •
        (nativeSameFFiniteStructureCechSheafProj X n (face q i) ≫
          nativeSameFFiniteCechStructureSlotRestriction X (Finset.erase_subset i.val q.val)) := by
  unfold nativeSameFFiniteStructureCechSheafDifferential nativeSameFFiniteStructureCechSheafProj
  exact Pi.lift_π _ q

def nativeSameFFiniteStructureCechSheafAugmentation :
    nativeStructureModule X ⟶ nativeSameFFiniteStructureCechSheafCochains X 0 :=
  Pi.lift (f := nativeSameFFiniteStructureCechSheafFamily X 0)
    (nativeSameFFiniteStructureCechSheafAugmentComponent X)

theorem nativeSameFFiniteStructureCechSheafAugmentation_proj
    (s : Intersection (nativeSameFFiniteAffineSize X) 0) :
    nativeSameFFiniteStructureCechSheafAugmentation X ≫
        nativeSameFFiniteStructureCechSheafProj X 0 s =
      nativeSameFFiniteStructureCechSheafAugmentComponent X s := by
  unfold nativeSameFFiniteStructureCechSheafAugmentation nativeSameFFiniteStructureCechSheafProj
  exact Pi.lift_π _ s

#print axioms nativeSameFFiniteStructureCechSheafProj_change
#print axioms nativeSameFFiniteStructureCechSheafDifferential_proj
#print axioms nativeSameFFiniteStructureCechSheafAugmentation_proj
end HigherReconstruction.D5ActualAffine
end
