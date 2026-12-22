import HigherReconstruction.HR42BoothCeActualStageChainInclusion

/-! A single inverse graded-Hom transition on Booth's actual finite
stages is surjective, using the checked coordinate retraction.
This is not surjectivity on cycles, a Reedy matching statement, or
an identification with a derived Hom. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
universe u v
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) {I : ℕ → Type u} [∀ n, DecidableEq (I n)] [DecidableEq (Sigma I)]
    (B : ∀ n, Module.Basis (I n) k (Term k R (N R X) n))

theorem boothActualCeStageHomComponents_restrict_surjective
    {s t : Finset (Sigma I)}
    (h : boothActualCeStageCells R X B s ⊆ boothActualCeStageCells R X B t)
    (Y : ℕ → Type v) [∀ n, AddCommGroup (Y n)] [∀ n, Module R (Y n)] :
    Function.Surjective
      (fun (f : ∀ n, ↥(boothActualCeStageTerm R X B t n) →ₗ[R] Y n) (n : ℕ) =>
        (f n).comp ((boothActualCeStageChainInclusion R X B (s:=s) (t:=t) h).f n)) := by
  intro g
  let S := boothActualCeStageCells R X B s
  let T := boothActualCeStageCells R X B t
  let ret (n : ℕ) : ↥(boothActualCeStageTerm R X B t n) →ₗ[R] ↥(boothActualCeStageTerm R X B s n) :=
    boothStageRetraction R (s:=S) (t:=T) n
  refine ⟨fun n => (g n).comp (ret n), ?_⟩
  funext n
  apply LinearMap.ext
  intro x
  let F := boothActualCeStageChainInclusion R X B (s:=s) (t:=t) h
  have e : ret n ((F.f n) x) = x :=
    congrArg (fun a : ↥(boothActualCeStageTerm R X B s n) →ₗ[R]
      ↥(boothActualCeStageTerm R X B s n) => a x)
        (boothStageRetraction_comp R (s:=S) (t:=T) h n)
  exact congrArg (fun w : ↥(boothActualCeStageTerm R X B s n) => g n w) e

#print axioms boothActualCeStageHomComponents_restrict_surjective
end HigherReconstruction.PCTensor.Words
end
