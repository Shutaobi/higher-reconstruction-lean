import HigherReconstruction.GZJetPathBilin
import HigherReconstruction.HR67GZOriginalAugmentationLengthOneProduct

/-! The full original path-coefficient ring with its actual convolution
and augmentation. The carrier includes paths in every degree. -/

noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedQuotient CompletedGinzburg PCTensor Jacobi Literal
open scoped Classical

universe u

def originalFullPathBilin (k : Type u) {I J : Type u} [Field k]
    (q : GradedQuiver I J) : Bilin k (q.Path → k) where
  one := chart.values unit
  mul := coeffMultiply
  left := coeff_unit_left
  right := coeff_unit_right
  assoc := prod_assoc

abbrev OriginalFullPathRing (k : Type u) {I J : Type u} [Field k]
    (q : GradedQuiver I J) := (originalFullPathBilin k q).carrier.T

variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

/-- These structures are the convolution structures, not the pointwise
multiplication on the underlying array of scalars. -/
def originalFullPathRingInst : Ring (OriginalFullPathRing k q) :=
  (originalFullPathBilin k q).carrier.ring
attribute [local instance] originalFullPathRingInst

def originalFullPathAlgebraInst : Algebra k (OriginalFullPathRing k q) :=
  (originalFullPathBilin k q).carrier.alg
attribute [local instance] originalFullPathAlgebraInst

theorem originalFullPath_mul (x y : OriginalFullPathRing k q) :
    (show q.Path → k from x * y) = prod x y := rfl

def originalFullPathAugmentRead : (q.Path → k) →ₗ[k] (I → k) :=
  originalNativeZeroAugment.comp (degreeProjection 0)

theorem originalFullPathAugmentRead_eval (x : q.Path → k) (i : I) :
    originalFullPathAugmentRead q x i = x (originalNativeEmptyPath q i) :=
  originalNativeZeroAugment_projection_read q x i

private theorem originalFullPathAugmentRead_unit :
    originalFullPathAugmentRead q (chart.values (unit (k:=k) (q:=q))) = 1 := by
  funext i
  change originalFullPathAugmentRead q (chart.values (unit (k:=k) (q:=q))) i = 1
  simp only [originalFullPathAugmentRead_eval, unit, LinearEquiv.apply_symm_apply,
    originalNativeEmptyPath, if_pos rfl]

def originalFullPathAugment : OriginalFullPathRing k q →ₐ[k] (I → k) where
  toFun := originalFullPathAugmentRead q
  map_zero' := map_zero (originalFullPathAugmentRead q)
  map_add' := map_add (originalFullPathAugmentRead q)
  map_one' := originalFullPathAugmentRead_unit q
  map_mul' := originalNativeZeroAugment_projection_product q
  commutes' := by
    intro a
    change originalFullPathAugmentRead q (a • chart.values (unit (k:=k) (q:=q))) =
      algebraMap k (I → k) a
    rw [map_smul, originalFullPathAugmentRead_unit, Algebra.algebraMap_eq_smul_one]

def originalFullPathAugmentationIdeal : Ideal (OriginalFullPathRing k q) :=
  RingHom.ker (originalFullPathAugment (k:=k) q).toRingHom

instance originalFullPathAugmentationIdeal_isTwoSided :
    (originalFullPathAugmentationIdeal (k:=k) q).IsTwoSided := by
  unfold originalFullPathAugmentationIdeal
  infer_instance

theorem originalFullPathAugmentationIdeal_mem (x : OriginalFullPathRing k q) :
    x ∈ originalFullPathAugmentationIdeal q ↔ OriginalLengthFloor 1 (show q.Path → k from x) := by
  change originalFullPathAugmentRead q x = 0 ↔ OriginalLengthFloor 1 x
  constructor
  · intro hx p hp
    have ht : p.arrows = [] := List.length_eq_zero_iff.mp (by omega)
    rcases p with ⟨i, w, hw⟩
    change w = [] at ht
    subst w
    exact (originalFullPathAugmentRead_eval q x i).symm.trans (congrFun hx i)
  · intro hx
    exact originalNativeZeroAugment_proj_zero hx

#print axioms originalFullPath_mul
#print axioms originalFullPathAugment
#print axioms originalFullPathAugmentationIdeal_isTwoSided
#print axioms originalFullPathAugmentationIdeal_mem
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
