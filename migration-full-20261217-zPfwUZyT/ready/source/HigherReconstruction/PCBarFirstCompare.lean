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

theorem reduce_term (q n : ℕ) (x : Term k R N q) :
    mapTerm (quotientArrow k R N I n) q (termMap (f.restrictScalars k) (map_smul f) q x) =
      stage I f q n (mapTerm (quotientArrow k R N I n) q x) := by
  induction q with
  | zero => exact (Outer.stageMap_mk I f n x).symm
  | succ q ih =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x r =>
      simpa only [stage,termMap,mapTerm_tmul,AlgHom.id_apply] using
        congrArg (fun a => a ⊗ₜ[k] (quotientArrow k R N I n).alg r) (ih x)

theorem completion_natural (q : ℕ) (x : Two k R N M q) :
    barCompletion k R N M I q (ordinary f q x) =
      completed I f q (barCompletion k R N M I q x) := by
  apply (twoEquiv k R N M I q).injective
  apply Subtype.ext
  funext n
  rw [completed_jet,completion_chart,completion_chart,completeTwo_eval,completeTwo_eval]
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    change mapTerm (quotientArrow k R N I n) q (termMap (f.restrictScalars k) (map_smul f) q x) ⊗ₜ[k]
      moduleMk k R M I n y =
      stage I f q n (mapTerm (quotientArrow k R N I n) q x) ⊗ₜ[k] moduleMk k R M I n y
    rw [reduce_term]

#print axioms completion_natural
end HigherReconstruction.PCTensor.Bar.First

