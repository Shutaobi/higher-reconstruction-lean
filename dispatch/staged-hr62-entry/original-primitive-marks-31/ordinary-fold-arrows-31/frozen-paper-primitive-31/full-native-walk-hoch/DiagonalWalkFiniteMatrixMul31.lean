import HigherReconstruction.DiagonalWalkFiniteMatrixCochain31

/-! Actual finite matrix composition for the given Table: sum only over
the middle label, preserving the original degree and binary operation. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
universe u v w
variable {k : Type u} [Field k] {S : Type w} [Fintype S]
variable (L : Table.{u,v,w} k S)
variable {p q n : ℤ}
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 125000
open scoped BigOperators

def matrixPost31 (e : p+q=n) (f : MatrixDegree31 L p) : MatrixDegree31 L q →ₗ[k] MatrixDegree31 L n where
  toFun g := fun x z => ∑ y : S, L.m e (f y z) (g x y)
  map_add' g h := by
    funext x z
    change (∑ y : S, L.m e (f y z) (g x y+h x y)) =
      (∑ y : S, L.m e (f y z) (g x y))+(∑ y : S, L.m e (f y z) (h x y))
    simp only [map_add,Finset.sum_add_distrib]
  map_smul' a g := by
    funext x z
    change (∑ y : S, L.m e (f y z) (a • g x y)) = a • ∑ y : S, L.m e (f y z) (g x y)
    simp only [map_smul,Finset.smul_sum]

theorem matrixPost31_apply (e : p+q=n) (f : MatrixDegree31 L p) (g : MatrixDegree31 L q) (x z : S) :
    matrixPost31 L e f g x z = ∑ y : S, L.m e (f y z) (g x y) := rfl

def matrixMul31 (e : p+q=n) : MatrixDegree31 L p →ₗ[k] MatrixDegree31 L q →ₗ[k] MatrixDegree31 L n where
  toFun f := matrixPost31 L e f
  map_add' f g := by
    apply LinearMap.ext
    intro h
    funext x z
    change (∑ y : S, L.m e (f y z+g y z) (h x y)) =
      (∑ y : S, L.m e (f y z) (h x y))+(∑ y : S, L.m e (g y z) (h x y))
    simp only [map_add,LinearMap.add_apply,Finset.sum_add_distrib]
  map_smul' a f := by
    apply LinearMap.ext
    intro h
    funext x z
    change (∑ y : S, L.m e (a • f y z) (h x y)) = a • ∑ y : S, L.m e (f y z) (h x y)
    simp only [map_smul,LinearMap.smul_apply,Finset.smul_sum]

theorem matrixMul31_apply (e : p+q=n) (f : MatrixDegree31 L p) (g : MatrixDegree31 L q) (x z : S) :
    matrixMul31 L e f g x z = ∑ y : S, L.m e (f y z) (g x y) := rfl

variable [DecidableEq S]

theorem matrixMul31_slots (e : p+q=n) {x y z : S}
    (f : (L.hom y z).X p) (g : (L.hom x y).X q) :
    matrixMul31 L e (matrixSlot31 L y z p f) (matrixSlot31 L x y q g) =
      matrixSlot31 L x z n (L.m e f g) := by
  funext a c
  rw [matrixMul31_apply]
  by_cases ha : a=x
  · subst a
    by_cases hc : c=z
    · subst c
      rw [matrixSlot31_self]
      rw [Finset.sum_eq_single y]
      · rw [matrixSlot31_self,matrixSlot31_self]
      · intro b _ hb
        rw [matrixSlot31_elseLeft L _ _ _ _ _ _ hb,map_zero,LinearMap.zero_apply]
      · simp
    · rw [matrixSlot31_elseRight L _ _ _ _ _ _ hc]
      apply Finset.sum_eq_zero
      intro b _
      rw [matrixSlot31_elseRight L _ _ _ _ _ _ hc,map_zero,LinearMap.zero_apply]
  · rw [matrixSlot31_elseLeft L _ _ _ _ _ _ ha]
    apply Finset.sum_eq_zero
    intro b _
    rw [matrixSlot31_elseLeft L _ _ _ _ _ _ ha,map_zero]

theorem matrixMul31_noncomposable (e : p+q=n) {x y y' z : S} (h : y≠y')
    (f : (L.hom y z).X p) (g : (L.hom x y').X q) :
    matrixMul31 L e (matrixSlot31 L y z p f) (matrixSlot31 L x y' q g) = 0 := by
  funext a c
  rw [matrixMul31_apply]
  change (∑ b : S, L.m e (matrixSlot31 L y z p f b c) (matrixSlot31 L x y' q g a b)) = 0
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb : b=y
  · subst b
    rw [matrixSlot31_elseRight L _ _ _ _ _ _ h,map_zero]
  · rw [matrixSlot31_elseLeft L _ _ _ _ _ _ hb,map_zero,LinearMap.zero_apply]

#print axioms matrixMul31
#print axioms matrixMul31_apply
#print axioms matrixMul31_slots
#print axioms matrixMul31_noncomposable
end HigherReconstruction.PointRecovery.Morita.Table
end
