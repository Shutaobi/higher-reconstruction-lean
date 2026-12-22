import HigherReconstruction.HR42BoothCeActualStageInducedTensorExact

/-! The original finite k-prefix has its explicit projection by the
original basis coordinates and the very same closed stage cells. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) {I : ℕ → Type u} [∀ n, DecidableEq (I n)] [DecidableEq (Sigma I)]
    (B : ∀ n, Module.Basis (I n) k (Term k R (N R X) n))
    (s : Finset (Sigma I)) (n : ℕ)

def boothActualCeStageInducedPrefixRetract :
    Term k R (N R X) n →ₗ[k] boothActualCeStageInducedPrefix R X B s n := by
  classical
  let C : Set (I n) := boothStageCells (boothActualCeStageCells R X B s) n
  let e := (B n).repr
  let q : (I n →₀ k) →ₗ[k] ↥(Finsupp.supported k k C) := Finsupp.restrictDom k k C
  let p : Term k R (N R X) n →ₗ[k] Term k R (N R X) n :=
    e.symm.toLinearMap.comp
      ((Finsupp.supported k k C).subtype.comp (q.comp e.toLinearMap))
  refine p.codRestrict (boothActualCeStageInducedPrefix R X B s n) ?_
  intro x
  change e (e.symm (q (e x)).val) ∈ Finsupp.supported k k C
  rw [e.apply_symm_apply]
  exact (q (e x)).property

theorem boothActualCeStageInducedPrefixRetract_subtype
    (x : boothActualCeStageInducedPrefix R X B s n) :
    boothActualCeStageInducedPrefixRetract R X B s n x.val = x := by
  classical
  let C : Set (I n) := boothStageCells (boothActualCeStageCells R X B s) n
  let e := (B n).repr
  let q : (I n →₀ k) →ₗ[k] ↥(Finsupp.supported k k C) := Finsupp.restrictDom k k C
  let y : ↥(Finsupp.supported k k C) := ⟨e x.val, x.property⟩
  have h0 : q.comp (Finsupp.supported k k C).subtype = LinearMap.id :=
    Finsupp.restrictDom_comp_subtype C
  have h : q y.val = y := congrArg
    (fun l : ↥(Finsupp.supported k k C) →ₗ[k] ↥(Finsupp.supported k k C) => l y) h0
  apply Subtype.ext
  change e.symm (q (e x.val)).val = x.val
  exact (congrArg (fun z : ↥(Finsupp.supported k k C) => e.symm z.val) h).trans
    (e.symm_apply_apply x.val)

#print axioms boothActualCeStageInducedPrefixRetract
#print axioms boothActualCeStageInducedPrefixRetract_subtype
end HigherReconstruction.PCTensor.Words
end
