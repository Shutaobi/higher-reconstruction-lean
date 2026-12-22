import HigherReconstruction.PCBarOuterJets
noncomputable section
namespace HigherReconstruction.PCTensor.Bar.Outer
open CompletedBarUnitInsertion CompletedBarUnitLimit CompletedBarAdicTower
open CompletedBarAdicProducts CompletedBarBirthLimit
open PCTensor.Faces
open scoped TensorProduct Classical
universe u
variable {k R N M : Type u} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    (I : Ideal R) (f : M →ₗ[R] M)

def ordinary (q : ℕ) : Module.End k (Two k R N M q) :=
  (f.restrictScalars k).lTensor (Term k R N q)

theorem comparison_natural (q : ℕ) (x : Two k R N M q) :
    completeTwo k R N M I q (ordinary (N:=N) f q x) =
      limit (N:=N) I f q (completeTwo k R N M I q x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a b =>
    apply Subtype.ext
    funext n
    change (completeTwo k R N M I q (a ⊗ₜ[k] f b)).val n =
      stageTwo (N:=N) I f q n ((completeTwo k R N M I q (a ⊗ₜ[k] b)).val n)
    simp only [completeTwo_eval,reduceTwo,TensorProduct.map_tmul]
    change _ ⊗ₜ[k] moduleMk k R M I n (f b) = _ ⊗ₜ[k] stageMap (k:=k) I f n (moduleMk k R M I n b)
    rw [stageMap_mk]
    rfl

def completed (q : ℕ) : Module.End k (TwoK k R N M I q) :=
  (twoEquiv k R N M I q).symm.toLinearMap.comp
    ((limit (N:=N) I f q).comp (twoEquiv k R N M I q).toLinearMap)

theorem completed_jet (q n : ℕ) (x : TwoK k R N M I q) :
    (twoEquiv k R N M I q (completed (N:=N) I f q x)).val n =
      stageTwo (N:=N) I f q n ((twoEquiv k R N M I q x).val n) := by
  change (twoEquiv k R N M I q ((twoEquiv k R N M I q).symm
    (limit (N:=N) I f q (twoEquiv k R N M I q x)))).val n = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem completed_continuous (q : ℕ) :
    @Continuous _ _ (fieldTop k R N M I q) (fieldTop k R N M I q) (completed (N:=N) I f q) := by
  rw [← tensorView_top k R N M I]
  exact point_factor _ _ _ fun n => ⟨n,stageTwo (N:=N) I f q n,completed_jet I f q n⟩

theorem completion_natural (q : ℕ) (x : Two k R N M q) :
    barCompletion k R N M I q (ordinary (N:=N) f q x) =
      completed (N:=N) I f q (barCompletion k R N M I q x) := by
  apply (twoEquiv k R N M I q).injective
  rw [completion_chart]
  change _ = twoEquiv k R N M I q ((twoEquiv k R N M I q).symm
    (limit (N:=N) I f q (twoEquiv k R N M I q (barCompletion k R N M I q x))))
  rw [LinearEquiv.apply_symm_apply,completion_chart]
  exact comparison_natural I f q x

#print axioms comparison_natural
#print axioms completed_continuous
#print axioms completion_natural
end HigherReconstruction.PCTensor.Bar.Outer

