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

def leftLimit (q : ℕ) : Module.End k (Complete k R N I q) where
  toFun x := ⟨fun n => stage I f q n (x.val n), by
    intro n
    change mapTerm (CompletedBarAdicTower.down k R N I (Nat.le_succ n)) q (stage I f q (n+1) (x.val (n+1))) =
      stage I f q n (x.val n)
    rw [stage_down]
    exact congrArg (stage I f q n) (x.property n)⟩
  map_add' x y := Subtype.ext (funext fun n => map_add (stage I f q n) _ _)
  map_smul' c x := Subtype.ext (funext fun n => map_smul (stage I f q n) c _)

theorem completed_tmul (q : ℕ) (x : Complete k R N I q) (y : M) :
    completed I f q (canonical (leftChart k R N I q).basis (moduleChart k R M I).basis (x ⊗ₜ[k] y)) =
      canonical (leftChart k R N I q).basis (moduleChart k R M I).basis (leftLimit I f q x ⊗ₜ[k] y) := by
  apply (twoEquiv k R N M I q).injective
  apply Subtype.ext
  funext n
  rw [completed_jet,twoEquiv_tmul,twoEquiv_tmul]
  rfl

variable [∀ i : ℕ, FiniteDimensional k (RingQuot R I i)]
  [∀ i : ℕ, FiniteDimensional k (ModuleQuot R N I i)] [IsAdicComplete I R]
  [IsAdicComplete I M] [Module.FinitePresentation R M]
attribute [local instance] lastModule scalarOrdinary scalarCompleted finiteLabels

theorem rebalance_natural_tmul (q : ℕ) (x : Complete k R N I q) (r : R) (y : M) :
    completed I f q (rebalance k R N M I q
      (fill k R N M I q (oneEquiv k R N I q
        (canonical (leftChart k R N I q).basis (ringChart k R I).basis (x ⊗ₜ[k] r)) ⊗ₜ[R] y))) =
    rebalance k R N M I q
      (fill k R N M I q (oneEquiv k R N I q
        (canonical (leftChart k R N I q).basis (ringChart k R I).basis
          (leftLimit I f q x ⊗ₜ[k] r)) ⊗ₜ[R] y)) := by
  rw [rebalance_tmul,rebalance_tmul,completed_tmul]

#print axioms completed_tmul
#print axioms rebalance_natural_tmul
end HigherReconstruction.PCTensor.Bar.First

