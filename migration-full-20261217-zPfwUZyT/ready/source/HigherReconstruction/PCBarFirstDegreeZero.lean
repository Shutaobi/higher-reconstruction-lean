import HigherReconstruction.PCBarFirstAction
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin CompletedBarUnitInsertion CompletedBarUnitLimit CompletedBarAdicTower
open CompletedBarAdicProducts CompletedBarBirthLimit CompletedBarAugmentedCone
open PCTensor.Faces PCTensor.Bar
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
variable {k R Λ : Type u} [Field k] [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ]
    [Algebra R Λ] [IsScalarTower k R Λ] (X : Data k Λ) (I : Ideal R)


theorem left_closed_continuous (F : Type u) [Field F] [Algebra F R] [Algebra F Λ]
    [IsScalarTower F R Λ] [IsAdicComplete I Λ] (a : Λ) :
    @Continuous _ _ (adicBasis I Λ).topology (adicBasis I Λ).topology
      (LinearMap.mulLeft R a) := by
  rw [← moduleView_top F R Λ I]
  exact point_factor _ _ _ fun n =>
    ⟨n,Outer.stageMap (k:=F) I (LinearMap.mulLeft R a) n,
      fun x => (Outer.stageMap_mk (k:=F) I (LinearMap.mulLeft R a) n x).symm⟩

#print axioms left_closed_continuous
end HigherReconstruction.PCTensor.Words

