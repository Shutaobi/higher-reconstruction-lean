import HigherReconstruction.HR42BoothCeActualClosedStage
import HigherReconstruction.HR42BoothCeActualFixedTerms

/-! The cofinal system of actual bounded bar terms exhausts every
positive right-e piece of the literal quotient. Stage maps need no
countable exhaustion or arbitrary replacement of the fixed word type. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) {I : ℕ → Type u} [∀ n, DecidableEq (I n)] [DecidableEq (Sigma I)]
    (B : ∀ n, Module.Basis (I n) k (Term k R (N R X) n))

theorem boothActualCeStagePositiveSurjective (hc : Function.Bijective (scalar R X))
    (n : ℕ) (z : ↥(X.piece (n+1) ⊓ boothCeRightFixed X)) :
    ∃ s : Finset (Sigma I), ∃ x : boothActualCeStageTerm R X B s n,
      boothActualCeStageWord R X B s n x = z.val := by
  let E := boothCePositiveTermEquiv R X hc n
  let t := E.symm z
  obtain ⟨s,x,hx⟩ := boothActualCeStageWord_covers R X B n t
  refine ⟨s,x,hx.trans ?_⟩
  exact (boothCePositiveTermEquiv_val R X hc n t).symm.trans
    (congrArg Subtype.val (E.apply_symm_apply z))

theorem boothActualCeStage_commonRefinement (s t : Finset (Sigma I)) :
    ∃ u : Finset (Sigma I),
      boothActualCeStageCells R X B s ⊆ boothActualCeStageCells R X B u ∧
      boothActualCeStageCells R X B t ⊆ boothActualCeStageCells R X B u := by
  let S := boothActualCeStageCells R X B s
  let T := boothActualCeStageCells R X B t
  refine ⟨S ∪ T, ?_, ?_⟩
  · intro i hi
    exact boothBarFiniteStage_contains (boothStageDrows R (boothCeCoordinateD R X B)) (S ∪ T)
      (Finset.mem_union.mpr (Or.inl hi))
  · intro i hi
    exact boothBarFiniteStage_contains (boothStageDrows R (boothCeCoordinateD R X B)) (S ∪ T)
      (Finset.mem_union.mpr (Or.inr hi))

theorem boothActualCeStageInclusion_word {s t : Finset (Sigma I)}
    (h : boothActualCeStageCells R X B s ⊆ boothActualCeStageCells R X B t)
    (n : ℕ) (x : boothActualCeStageTerm R X B s n) :
    boothActualCeStageWord R X B t n (boothStageInclusion R h n x) =
      boothActualCeStageWord R X B s n x := rfl

theorem boothActualCeStageInclusion_D {s t : Finset (Sigma I)}
    (h : boothActualCeStageCells R X B s ⊆ boothActualCeStageCells R X B t)
    (n : ℕ) (x : boothActualCeStageTerm R X B s (n+1)) :
    boothStageInclusion R h n (boothActualCeStageD R X B s n x) =
      boothActualCeStageD R X B t n (boothStageInclusion R h (n+1) x) :=
  Subtype.ext rfl

theorem boothActualCeStageInclusion_aug {s t : Finset (Sigma I)}
    (h : boothActualCeStageCells R X B s ⊆ boothActualCeStageCells R X B t)
    (x : boothActualCeStageTerm R X B s 0) :
    boothActualCeStageAug R X B t (boothStageInclusion R h 0 x) =
      boothActualCeStageAug R X B s x := rfl

theorem boothActualCeStageInclusion_comp {s t u : Finset (Sigma I)}
    (h : boothActualCeStageCells R X B s ⊆ boothActualCeStageCells R X B t)
    (j : boothActualCeStageCells R X B t ⊆ boothActualCeStageCells R X B u)
    (n : ℕ) (x : boothActualCeStageTerm R X B s n) :
    boothStageInclusion R j n (boothStageInclusion R h n x) =
      boothStageInclusion R (fun _ hi => j (h hi)) n x :=
  Subtype.ext rfl

#print axioms boothActualCeStagePositiveSurjective
#print axioms boothActualCeStage_commonRefinement
#print axioms boothActualCeStageInclusion_word
#print axioms boothActualCeStageInclusion_D
#print axioms boothActualCeStageInclusion_aug
#print axioms boothActualCeStageInclusion_comp
end HigherReconstruction.PCTensor.Words
end
