import HigherReconstruction.HR67VdBSplitVertexIdempotents
import Mathlib.Algebra.Module.LinearMap.End

/-! The two actions are those of the same split augmentation algebra.
Since that algebra is commutative, a right action is equivalently the
second commuting algebra map into the same linear End. The corner
projectors and their laws are constructed, not supplied. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open scoped Classical BigOperators

universe u
variable {k I X : Type u} [Field k] [AddCommGroup X] [Module k X]
  (L R : (I → k) →ₐ[k] Module.End k X)

def vdBCornerProjection (i j : I) : Module.End k X :=
  L (vdBSplitVertex k i) * R (vdBSplitVertex k j)

private theorem vdBSplitActions_middleSwap
    (comm : ∀ s t : I → k, Commute (L s) (R t))
    (s t u v : I → k) :
    (L s * R t) * (L u * R v) = L (s*u) * R (t*v) := by
  rw [map_mul, map_mul]
  calc
    _ = L s * ((R t * L u) * R v) := by simp only [mul_assoc]
    _ = L s * ((L u * R t) * R v) := by rw [(comm u t).eq.symm]
    _ = _ := by simp only [mul_assoc]

theorem vdBCornerProjection_product
    (comm : ∀ s t : I → k, Commute (L s) (R t)) (i j a b : I) :
    vdBCornerProjection L R i j * vdBCornerProjection L R a b =
      if i = a ∧ j = b then vdBCornerProjection L R i j else 0 := by
  unfold vdBCornerProjection
  rw [vdBSplitActions_middleSwap L R comm, vdBSplitVertex_mul, vdBSplitVertex_mul]
  by_cases hi : i = a
  · by_cases hj : j = b
    · simp [hi, hj]
    · simp [hi, hj]
  · simp [hi]

theorem vdBCornerProjection_sum [Fintype I] :
    (∑ i : I, ∑ j : I, vdBCornerProjection L R i j) = 1 := by
  have hL : (∑ i : I, L (vdBSplitVertex k i)) = 1 := by
    rw [← map_sum, vdBSplitVertex_sum, map_one]
  have hR : (∑ j : I, R (vdBSplitVertex k j)) = 1 := by
    rw [← map_sum, vdBSplitVertex_sum, map_one]
  calc
    _ = ∑ i : I, L (vdBSplitVertex k i) * (∑ j : I, R (vdBSplitVertex k j)) := by
      apply Finset.sum_congr rfl
      intro i _
      let act : Module.End k X →+ Module.End k X :=
        { toFun := fun F => L (vdBSplitVertex k i) * F
          map_zero' := mul_zero _
          map_add' := fun F G => mul_add _ F G }
      change (∑ j : I, act (R (vdBSplitVertex k j))) =
        act (∑ j : I, R (vdBSplitVertex k j))
      rw [map_sum]
    _ = _ := by simp only [hR, mul_one, hL]

theorem vdBCornerProjection_actions
    (comm : ∀ s t : I → k, Commute (L s) (R t)) (i j : I) (s t : I → k) :
    vdBCornerProjection L R i j * (L s * R t) =
      (s i * t j) • vdBCornerProjection L R i j := by
  unfold vdBCornerProjection
  calc
    _ = L (vdBSplitVertex k i * s) * R (vdBSplitVertex k j * t) :=
      vdBSplitActions_middleSwap L R comm _ _ _ _
    _ = L (s i • vdBSplitVertex k i) * R (t j • vdBSplitVertex k j) := by
      rw [mul_comm (vdBSplitVertex k i) s, mul_comm (vdBSplitVertex k j) t,
        vdBSplitVertex_scalar, vdBSplitVertex_scalar]
    _ = _ := by
      rw [map_smul, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]

#print axioms vdBCornerProjection_product
#print axioms vdBCornerProjection_sum
#print axioms vdBCornerProjection_actions
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
