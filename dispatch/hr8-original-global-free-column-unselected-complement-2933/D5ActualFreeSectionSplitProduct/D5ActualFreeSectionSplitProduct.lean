import Mathlib.LinearAlgebra.Prod

/-! A specified free summand determines its own complement, the
kernel of that exact retraction. No independently chosen M or
abstract product equivalence is needed for the free-column push. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u
variable {R X : Type u} [CommRing R] [AddCommGroup X] [Module R X]

structure NativeActualFreeSectionSplit (R X : Type u) [CommRing R] [AddCommGroup X] [Module R X] where
  inc : R →ₗ[R] X
  proj : X →ₗ[R] R
  split : ∀ r : R, proj (inc r) = r

namespace NativeActualFreeSectionSplit
variable (F : NativeActualFreeSectionSplit R X)

def toComplement : X →ₗ[R] LinearMap.ker F.proj :=
  (LinearMap.id - F.inc.comp F.proj).codRestrict (LinearMap.ker F.proj) (by
    intro x
    change F.proj (x - F.inc (F.proj x)) = 0
    rw [map_sub, F.split, sub_self])

def coordinates : X ≃ₗ[R] R × LinearMap.ker F.proj := by
  let φ := F.proj.prod F.toComplement
  have firstPair (z : R × LinearMap.ker F.proj) :
      F.proj (F.inc z.1 + (z.2 : X)) = z.1 := by
    rw [map_add, F.split, LinearMap.mem_ker.mp z.2.property, add_zero]
  exact
    { toFun := φ
      invFun := fun z => F.inc z.1 + (z.2 : X)
      left_inv := fun x => by
        change F.inc (F.proj x) + (x - F.inc (F.proj x)) = x
        rw [add_comm (F.inc (F.proj x)), sub_add_cancel]
      right_inv := fun z => Prod.ext (firstPair z) (by
        apply Subtype.ext
        change F.inc z.1 + (z.2 : X) - F.inc (F.proj (F.inc z.1 + (z.2 : X))) = (z.2 : X)
        rw [firstPair z, add_comm (F.inc z.1), add_sub_cancel_right])
      map_add' := φ.map_add
      map_smul' := φ.map_smul }

theorem coordinates_original_free (r : R) : F.coordinates (F.inc r) = (r,0) := by
  apply Prod.ext
  · exact F.split r
  · apply Subtype.ext
    change F.inc r - F.inc (F.proj (F.inc r)) = 0
    rw [F.split, sub_self]

#print axioms coordinates
#print axioms coordinates_original_free
end NativeActualFreeSectionSplit
end HigherReconstruction.D5ActualAffine
end
