import HigherReconstruction.GZLiteralZero
import HigherReconstruction.GZJetPathIdeal

/-! The two presentations of degree zero in §6.5 list the same literal
paths: word degree zero and cohomological degree zero. Reindex their full
coefficient products, preserving convolution and the distinguished
restrictions; this is not a map of finite-support polynomial paths. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open CompletedPathProduct (wordDegree)
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

def ordinaryZeroIndices (q : GradedQuiver I J) : DegreeZero q ≃ PathDegree q 0 where
  toFun p := ⟨p.val, by
    unfold degree
    rw [p.property]
    rfl⟩
  invFun p := ⟨p.val, by
    have h := p.property
    unfold degree at h
    omega⟩
  left_inv p := Subtype.ext rfl
  right_inv p := Subtype.ext rfl

def ordinaryZeroCoefficients : (DegreeZero q → k) →ₗ[k] ZeroArray k q where
  toFun x p := x ((ordinaryZeroIndices q).symm p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ordinaryZeroCoefficients_continuous :
    @Continuous _ _ (pointTopology (fun (f : DegreeZero q → k) p => f p))
      (JetQuotient.sourceTopology k (PathDegree q 0))
      (ordinaryZeroCoefficients (k:=k) (q:=q)) := by
  unfold JetQuotient.sourceTopology
  exact continuous_point _ (fun p => point_continuous (fun (f : DegreeZero q → k) j => f j)
    ((ordinaryZeroIndices q).symm p))

theorem ordinaryZeroCoefficients_restrict (x : q.Path → k) :
    ordinaryZeroCoefficients (restrictZero x) = degreeProjection 0 x := rfl

theorem ordinaryZeroCoefficients_extend (x : DegreeZero q → k) :
    extendLinear 0 (ordinaryZeroCoefficients x) = zeroExtend x := by
  funext p
  change (if h : degree I J q p = 0 then x ((ordinaryZeroIndices q).symm ⟨p, h⟩) else 0) =
    (if h : wordDegree q p.arrows = 0 then x ⟨p, h⟩ else 0)
  by_cases h : wordDegree q p.arrows = 0
  · have hd : degree I J q p = 0 := (ordinaryZeroIndices q ⟨p, h⟩).property
    rw [dif_pos hd, dif_pos h]
    exact congrArg x (Subtype.ext rfl)
  · have hd : degree I J q p ≠ 0 := fun hz => h ((ordinaryZeroIndices q).symm ⟨p, hz⟩).property
    rw [dif_neg hd, dif_neg h]

theorem ordinaryZeroCoefficients_mul (x y : DegreeZero q → k) :
    ordinaryZeroCoefficients (prodZero x y) =
      zeroMul (ordinaryZeroCoefficients x) (ordinaryZeroCoefficients y) := by
  simp only [prodZero, ordinaryZeroCoefficients_restrict, zeroMul, ordinaryZeroCoefficients_extend]

#print axioms ordinaryZeroCoefficients_continuous
#print axioms ordinaryZeroCoefficients_restrict
#print axioms ordinaryZeroCoefficients_mul
end HigherReconstruction.PCDual.GZ.Literal
end
