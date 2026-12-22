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

variable (I : Ideal R) (f g : Module.End R N)

theorem stage_comp (q n : ℕ) (x : Left k R N I q n) :
    stage I (f.comp g) q n x = stage I f q n (stage I g q n x) := by
  induction q with
  | zero => exact Outer.stage_comp I f g n x
  | succ q ih =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x r =>
      simpa only [stage,termMap,mapTerm_tmul,AlgHom.id_apply] using
        congrArg (fun a => a ⊗ₜ[k] r) (ih x)

theorem stage_id (q n : ℕ) (x : Left k R N I q n) :
    stage I (LinearMap.id (R:=R)) q n x = x := by
  induction q with
  | zero => exact Outer.stage_id I n x
  | succ q ih =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x r =>
      simpa only [stage,termMap,mapTerm_tmul,AlgHom.id_apply] using
        congrArg (fun a => a ⊗ₜ[k] r) (ih x)

theorem completed_comp (q : ℕ) (x : TwoK k R N M I q) :
    completed I (f.comp g) q x = completed I f q (completed I g q x) := by
  apply (twoEquiv k R N M I q).injective
  apply Subtype.ext
  funext n
  rw [completed_jet,completed_jet,completed_jet]
  let t := (twoEquiv k R N M I q x).val n
  change stageTwo I (f.comp g) q n t = stageTwo I f q n (stageTwo I g q n t)
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    change stage I (f.comp g) q n x ⊗ₜ[k] y = stage I f q n (stage I g q n x) ⊗ₜ[k] y
    rw [stage_comp]

theorem completed_id (q : ℕ) (x : TwoK k R N M I q) :
    completed I (LinearMap.id (R:=R)) q x = x := by
  apply (twoEquiv k R N M I q).injective
  apply Subtype.ext
  funext n
  rw [completed_jet]
  let t := (twoEquiv k R N M I q x).val n
  change stageTwo I (LinearMap.id (R:=R)) q n t = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    change stage I (LinearMap.id (R:=R)) q n x ⊗ₜ[k] y = x ⊗ₜ[k] y
    rw [stage_id]

#print axioms completed_comp
#print axioms completed_id
end HigherReconstruction.PCTensor.Bar.First

