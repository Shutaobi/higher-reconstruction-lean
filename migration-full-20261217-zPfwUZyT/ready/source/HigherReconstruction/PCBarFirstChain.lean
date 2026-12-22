import HigherReconstruction.PCBarFirstJets
noncomputable section
namespace HigherReconstruction.PCTensor.Bar.First
open CompletedBarUnitInsertion CompletedBarUnitLimit CompletedBarAdicTower
open CompletedBarAdicProducts CompletedBarBirthLimit
open PCTensor.Faces
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
variable {k R N M : Type u} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]

variable (I : Ideal R) (f : Module.End R N)

theorem ordinary_chain (q : ℕ) (x : Two k R N M (q+1)) :
    ordinary f q (diff k R N M q x) = diff k R N M q (ordinary f (q+1) x) := by
  let a : Arrow k R R N N := ⟨AlgHom.id k R,f.restrictScalars k,map_smul f⟩
  let b : Arrow k R R M M := ⟨AlgHom.id k R,LinearMap.id,fun _ _ => rfl⟩
  exact diff_natural a b rfl q x

theorem completed_chain (q : ℕ) (x : TwoK k R N M I (q+1)) :
    completed I f q (completedFaces k R N M I q x) =
      completedFaces k R N M I q (completed I f (q+1) x) := by
  apply (twoEquiv k R N M I q).injective
  apply Subtype.ext
  funext n
  rw [completed_jet,faces_chart,diffLimit_eval,faces_chart,diffLimit_eval,completed_jet]
  let a : Arrow k (RingQuot R I n) (RingQuot R I n)
      (ModuleQuot R N I n) (ModuleQuot R N I n) :=
    ⟨AlgHom.id k _,Outer.stageMap (k:=k) I f n,Outer.stage_action I f n⟩
  let b : Arrow k (RingQuot R I n) (RingQuot R I n)
      (ModuleQuot R M I n) (ModuleQuot R M I n) :=
    ⟨AlgHom.id k _,LinearMap.id,fun _ _ => rfl⟩
  exact diff_natural a b rfl q _

#print axioms ordinary_chain
#print axioms completed_chain
end HigherReconstruction.PCTensor.Bar.First

