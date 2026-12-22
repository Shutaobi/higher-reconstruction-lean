
import HigherReconstruction.GZJetPathBilin
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Jacobi
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

theorem boundary_grade (E : CoefficientDifferential (k:=k) q) (x : PathDegree q (-1) → k) :
    homogeneous 0 (E.d (extendLinear (-1) x)) :=
  E.grade (-1) _ (extend_homogeneous (-1) x)

theorem prod_zero_left (x : q.Path → k) : prod 0 x = 0 := by
  funext p
  unfold prod CompletedPathProduct.mul
  simp only [val_full_zero,zero_mul,CompletedPathProduct.sumCuts_zero]
  rfl

theorem prod_zero_right (x : q.Path → k) : prod x 0 = 0 := by
  funext p
  unfold prod CompletedPathProduct.mul
  simp only [val_full_zero,mul_zero,CompletedPathProduct.sumCuts_zero]
  rfl

def boundaryIdeal (E : CoefficientDifferential (k:=k) q) :
    (zeroBilin (k:=k) (q:=q)).Two (boundariesZero E) where
  left := by
    intro x z hz
    obtain ⟨y,rfl⟩ := hz
    let v := prod (extendLinear 0 x) (extendLinear (-1) y)
    have hv : homogeneous (-1) v := prod_homogeneous (extend_homogeneous 0 x)
      (extend_homogeneous (-1) y)
    refine ⟨degreeProjection (-1) v,?_⟩
    change degreeProjection 0 (E.d (extendLinear (-1) (degreeProjection (-1) v))) =
      zeroMul x (degreeProjection 0 (E.d (extendLinear (-1) y)))
    rw [extend_project (-1) hv,zeroMul,extend_project 0 (boundary_grade E y)]
    dsimp only [v]
    rw [E.leibniz,degreeZero_closed,prod_zero_left,zero_add,signed_zero (extend_homogeneous 0 x)]
  right := by
    intro z x hz
    obtain ⟨y,rfl⟩ := hz
    let v := prod (extendLinear (-1) y) (extendLinear 0 x)
    have hv : homogeneous (-1) v := prod_homogeneous (extend_homogeneous (-1) y)
      (extend_homogeneous 0 x)
    refine ⟨degreeProjection (-1) v,?_⟩
    change degreeProjection 0 (E.d (extendLinear (-1) (degreeProjection (-1) v))) =
      zeroMul (degreeProjection 0 (E.d (extendLinear (-1) y))) x
    rw [extend_project (-1) hv,zeroMul,extend_project 0 (boundary_grade E y)]
    dsimp only [v]
    rw [E.leibniz,degreeZero_closed,prod_zero_right,add_zero]

def hZeroAlgebra (E : CoefficientDifferential (k:=k) q) : Jacobi.Carrier k :=
  (boundaryIdeal E).quotient.carrier

#print axioms boundaryIdeal
#print axioms hZeroAlgebra
end HigherReconstruction.PCDual.GZ.Literal

