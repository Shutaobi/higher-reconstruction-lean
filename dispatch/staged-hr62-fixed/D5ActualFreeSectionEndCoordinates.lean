import D5ActualFreeSectionSplitProduct
import Mathlib.Algebra.Algebra.Equiv

/-! The actual split coordinates conjugate the endomorphism action,
and the action on the free unit reads at the original split vector. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualFreeSectionSplit
universe u
variable {R X : Type u} [CommRing R] [AddCommGroup X] [Module R X]

def endCoordinates (F : NativeActualFreeSectionSplit R X) :
    Module.End R X ≃ₐ[R] Module.End R (R × LinearMap.ker F.proj) := by
  let e := F.coordinates
  refine { (e.arrowCongr e).toEquiv with
    map_mul' := ?_
    map_add' := (e.arrowCongr e).map_add
    commutes' := ?_ }
  · intro a b
    apply LinearMap.ext
    intro x
    change e (a (b (e.symm x))) = e (a (e.symm (e (b (e.symm x)))))
    rw [e.symm_apply_apply]
  · intro r
    apply LinearMap.ext
    intro x
    change e (r • e.symm x) = r • x
    rw [map_smul, e.apply_symm_apply]

theorem endCoordinates_reads (F : NativeActualFreeSectionSplit R X) (f : Module.End R X)
    (x : R × LinearMap.ker F.proj) :
    F.endCoordinates f x = F.coordinates (f (F.coordinates.symm x)) := rfl

theorem endCoordinates_free_unit (F : NativeActualFreeSectionSplit R X) (f : Module.End R X) :
    F.endCoordinates f (1,0) = F.coordinates (f (F.inc 1)) := by
  have h : F.coordinates.symm (1,0) = F.inc 1 := by
    apply F.coordinates.injective
    rw [F.coordinates.apply_symm_apply, F.coordinates_original_free]
  rw [F.endCoordinates_reads, h]

#print axioms endCoordinates
#print axioms endCoordinates_reads
#print axioms endCoordinates_free_unit
end HigherReconstruction.D5ActualAffine.NativeActualFreeSectionSplit
end
