import HigherReconstruction.PCBarOuterComparison
noncomputable section
namespace HigherReconstruction.PCTensor.Bar.Outer
open CompletedBarUnitInsertion CompletedBarUnitLimit CompletedBarAdicTower
open CompletedBarAdicProducts CompletedBarBirthLimit
open PCTensor.Faces
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
variable {k R N M : Type u} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]

theorem last_diff (f : M →ₗ[k] M) (law : ∀ (r : R) (y : M), f (r • y) = r • f y)
    (q : ℕ) (x : Two k R N M (q+1)) :
    f.lTensor (Term k R N q) (diff k R N M q x) =
      diff k R N M q (f.lTensor (Term k R N (q+1)) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x m =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul,map_zero]
    | add x y hx hy => simp only [TensorProduct.add_tmul,map_add,hx,hy]
    | tmul z r =>
      rw [diff_tmul,LinearMap.lTensor_tmul,diff_tmul,map_add,map_smul,
        LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,law]

variable (I : Ideal R) (f : M →ₗ[R] M)

theorem ordinary_chain (q : ℕ) (x : Two k R N M (q+1)) :
    ordinary f q (diff k R N M q x) = diff k R N M q (ordinary f (q+1) x) :=
  last_diff (f.restrictScalars k) (map_smul f) q x

theorem completed_chain (q : ℕ) (x : TwoK k R N M I (q+1)) :
    completed I f q (completedFaces k R N M I q x) =
      completedFaces k R N M I q (completed I f (q+1) x) := by
  apply (twoEquiv k R N M I q).injective
  apply Subtype.ext
  funext n
  rw [completed_jet,faces_chart,diffLimit_eval,faces_chart,diffLimit_eval,completed_jet]
  exact last_diff (stageMap (k:=k) I f n) (stage_action I f n) q _

#print axioms ordinary_chain
#print axioms completed_chain
end HigherReconstruction.PCTensor.Bar.Outer

