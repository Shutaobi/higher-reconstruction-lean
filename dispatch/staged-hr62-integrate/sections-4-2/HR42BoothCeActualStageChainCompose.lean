import HigherReconstruction.HR42BoothCeActualStageChainInclusion

/-! Composition of three genuine closed finite-stage inclusions in the
same native R-linear ChainMap type, with the same retained augmentation.
This law is on the actual diagram, independently of h and of derived Ind. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) {I : ℕ → Type u} [∀ n, DecidableEq (I n)] [DecidableEq (Sigma I)]
    (B : ∀ n, Module.Basis (I n) k (Term k R (N R X) n))

private theorem boothActualCeStageChainMap_eq_of_f {s t : Finset (Sigma I)}
    {F G : CompletedBarAugmentedCone.ChainMap
      (fun n => ↥(boothActualCeStageTerm R X B s n))
      (fun n => ↥(boothActualCeStageTerm R X B t n))
      (boothActualCeStageD R X B s) (boothActualCeStageD R X B t)}
    (h : F.f = G.f) : F = G := by
  cases F with
  | mk f hf =>
    cases G with
    | mk g hg =>
      change f = g at h
      subst g
      rfl

variable {s t v : Finset (Sigma I)}
    (h : boothActualCeStageCells R X B s ⊆ boothActualCeStageCells R X B t)
    (j : boothActualCeStageCells R X B t ⊆ boothActualCeStageCells R X B v)

/-- Composition as an actual ChainMap, with its original commutation. -/
def boothActualCeStageChainCompose :
    CompletedBarAugmentedCone.ChainMap
      (fun n => ↥(boothActualCeStageTerm R X B s n))
      (fun n => ↥(boothActualCeStageTerm R X B v n))
      (boothActualCeStageD R X B s) (boothActualCeStageD R X B v) := by
  let F := boothActualCeStageChainInclusion R X B (s:=s) (t:=t) h
  let G := boothActualCeStageChainInclusion R X B (s:=t) (t:=v) j
  refine ⟨fun n => (G.f n).comp (F.f n), fun n x => ?_⟩
  exact (congrArg (fun y : boothActualCeStageTerm R X B t n => G.f n y)
    (F.comm n x)).trans (G.comm n (F.f (n+1) x))

theorem boothActualCeStageChainCompose_eq_inclusion :
    boothActualCeStageChainCompose R X B (s:=s) (t:=t) (v:=v) h j =
      boothActualCeStageChainInclusion R X B (s:=s) (t:=v) (fun _ hi => j (h hi)) := by
  apply boothActualCeStageChainMap_eq_of_f R X B (s:=s) (t:=v)
  funext n
  apply LinearMap.ext
  intro x
  exact boothActualCeStageInclusion_comp R X B (s:=s) (t:=t) (u:=v) h j n x

theorem boothActualCeStageChainCompose_augmentation :
    (boothActualCeStageAug R X B v).comp
      ((boothActualCeStageChainCompose R X B (s:=s) (t:=t) (v:=v) h j).f 0) =
        boothActualCeStageAug R X B s := by
  let Augment (P : CompletedBarAugmentedCone.ChainMap
      (fun n => ↥(boothActualCeStageTerm R X B s n))
      (fun n => ↥(boothActualCeStageTerm R X B v n))
      (boothActualCeStageD R X B s) (boothActualCeStageD R X B v)) :=
    (boothActualCeStageAug R X B v).comp (P.f 0)
  exact (congrArg Augment (boothActualCeStageChainCompose_eq_inclusion R X B
    (s:=s) (t:=t) (v:=v) h j)).trans
      (boothActualCeStageChainInclusion_augmentation R X B (s:=s) (t:=v) (fun _ hi => j (h hi)))

#print axioms boothActualCeStageChainCompose_eq_inclusion
#print axioms boothActualCeStageChainCompose_augmentation
end HigherReconstruction.PCTensor.Words
end
