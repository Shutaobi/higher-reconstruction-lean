import HigherReconstruction.HR42BoothCeActualClosedStageCarrier
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Basic

/-! The term on the actual finite D-closed Booth stage is projective
over the unchanged corner coefficient ring R: restrict ambient
finite-support coordinates to precisely its selected cells. This does
not split the stage differential or assert projectivity over Λ. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) {I : ℕ → Type u} [∀ n, DecidableEq (I n)] [DecidableEq (Sigma I)]
    (B : ∀ n, Module.Basis (I n) k (Term k R (N R X) n))

theorem boothActualCeStageTerm_projective (s : Finset (Sigma I)) (n : ℕ) :
    Module.Projective R ↥(boothActualCeStageTerm R X B s n) := by
  classical
  let C := boothStageCells (boothActualCeStageCells R X B s) n
  change Module.Projective R ↥(Finsupp.supported R R C)
  let i : ↥(Finsupp.supported R R C) →ₗ[R] (I n →₀ R) :=
    (Finsupp.supported R R C).subtype
  let p : (I n →₀ R) →ₗ[R] ↥(Finsupp.supported R R C) := Finsupp.restrictDom R R C
  have e : p.comp i = LinearMap.id := Finsupp.restrictDom_comp_subtype C
  exact Module.Projective.of_split i p e

#print axioms boothActualCeStageTerm_projective
end HigherReconstruction.PCTensor.Words
end
