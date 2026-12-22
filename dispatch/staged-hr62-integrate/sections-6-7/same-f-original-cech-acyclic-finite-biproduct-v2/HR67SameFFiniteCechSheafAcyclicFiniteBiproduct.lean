import HigherReconstruction.HR67SameFFiniteStructureCechSheafProductDifferential
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! The finite-direct-sum step for the actual original Čech row.
Put a bicone on its chosen product, leaving the point and projections
unchanged: the summands are exactly the original open direct images.
Thus slotwise zero under an additive functor to the original base
implies zero on the entire row. The affine right-derived slot
vanishing is a separate input and no derived object is defined here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable (X : Scheme.{u}) [CompactSpace X] (n : ℕ)

def nativeSameFFiniteStructureCechSheafBicone :
    Bicone (nativeSameFFiniteStructureCechSheafFamily X n) :=
  Bicone.ofLimitCone (limit.isLimit (Discrete.functor
    (nativeSameFFiniteStructureCechSheafFamily X n)))

theorem nativeSameFFiniteStructureCechSheafBicone_proj
    (s : Intersection (nativeSameFFiniteAffineSize X) n) :
    (nativeSameFFiniteStructureCechSheafBicone X n).π s =
      nativeSameFFiniteStructureCechSheafProj X n s :=
  rfl

def nativeSameFFiniteStructureCechSheafBicone_isBilimit :
    (nativeSameFFiniteStructureCechSheafBicone X n).IsBilimit :=
  biconeIsBilimitOfLimitConeOfIsLimit (limit.isLimit (Discrete.functor
    (nativeSameFFiniteStructureCechSheafFamily X n)))

theorem nativeSameFFiniteStructureCechSheaf_isZero_of_slots
    {R : CommRingCat.{u}} (G : X.Modules ⥤ (Spec R).Modules) [G.Additive]
    (h : ∀ s : Intersection (nativeSameFFiniteAffineSize X) n,
      IsZero (G.obj (nativeSameFFiniteStructureCechSheafFamily X n s))) :
    IsZero (G.obj (nativeSameFFiniteStructureCechSheafCochains X n)) := by
  let b := nativeSameFFiniteStructureCechSheafBicone X n
  have ht : ∑ s : Intersection (nativeSameFFiniteAffineSize X) n, b.π s ≫ b.ι s = 𝟙 b.pt :=
    CategoryTheory.Limits.IsBilimit.total (nativeSameFFiniteStructureCechSheafBicone_isBilimit X n)
  apply (IsZero.iff_id_eq_zero _).2
  change 𝟙 (G.obj b.pt) = 0
  rw [← G.map_id b.pt, ← ht, G.map_sum]
  apply Finset.sum_eq_zero
  intro s _
  rw [G.map_comp, (h s).eq_zero_of_tgt (G.map (b.π s)), Limits.zero_comp]

#print axioms nativeSameFFiniteStructureCechSheafBicone_proj
#print axioms nativeSameFFiniteStructureCechSheafBicone_isBilimit
#print axioms nativeSameFFiniteStructureCechSheaf_isZero_of_slots
end HigherReconstruction.D5ActualAffine
end
