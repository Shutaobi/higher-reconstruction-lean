import HigherReconstruction.PCBarOuterIdempotent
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
    (I : Ideal R) (f g : M →ₗ[R] M)

theorem stage_comp (n : ℕ) (y : ModuleQuot R M I n) :
    stageMap (k:=k) I (f.comp g) n y =
      stageMap (k:=k) I f n (stageMap (k:=k) I g n y) := by
  obtain ⟨y,rfl⟩ := moduleMk_surj k R M I n y
  simp only [stageMap_mk,LinearMap.comp_apply]

theorem stage_id (n : ℕ) (y : ModuleQuot R M I n) :
    stageMap (k:=k) I (LinearMap.id (R:=R)) n y = y := by
  obtain ⟨y,rfl⟩ := moduleMk_surj k R M I n y
  rw [stageMap_mk,LinearMap.id_apply]

theorem completed_comp (q : ℕ) (x : TwoK k R N M I q) :
    completed I (f.comp g) q x = completed I f q (completed I g q x) := by
  apply (twoEquiv k R N M I q).injective
  apply Subtype.ext; funext n
  rw [completed_jet,completed_jet,completed_jet]
  let t := (twoEquiv k R N M I q x).val n
  change stageTwo (N:=N) I (f.comp g) q n t = stageTwo (N:=N) I f q n (stageTwo (N:=N) I g q n t)
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a b =>
    change a ⊗ₜ[k] stageMap (k:=k) I (f.comp g) n b =
      a ⊗ₜ[k] stageMap (k:=k) I f n (stageMap (k:=k) I g n b)
    rw [stage_comp]

theorem completed_id (q : ℕ) (x : TwoK k R N M I q) :
    completed I (LinearMap.id (R:=R)) q x = x := by
  apply (twoEquiv k R N M I q).injective
  apply Subtype.ext; funext n
  rw [completed_jet]
  let t := (twoEquiv k R N M I q x).val n
  change stageTwo (N:=N) I (LinearMap.id (R:=R)) q n t = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a b =>
    change a ⊗ₜ[k] stageMap (k:=k) I (LinearMap.id (R:=R)) n b = a ⊗ₜ[k] b
    rw [stage_id]

#print axioms completed_comp
#print axioms completed_id
end HigherReconstruction.PCTensor.Bar.Outer

