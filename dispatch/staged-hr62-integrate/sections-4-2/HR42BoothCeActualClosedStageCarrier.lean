import HigherReconstruction.HR42BoothStageRestrictedDifferential
import HigherReconstruction.HR42BoothCePrefixCoordinates

/-! The actual bar coordinates have their original finite D-closure.
This carrier/coverage leaf does not elaborate the restricted
differential and its quotient read simultaneously. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) {I : ℕ → Type u} [∀ n, DecidableEq (I n)] [DecidableEq (Sigma I)]
    (B : ∀ n, Module.Basis (I n) k (Term k R (N R X) n))


abbrev boothActualCeStageCells (s : Finset (Sigma I)) :=
  boothStageClosed R (boothCeCoordinateD R X B) s

abbrev boothActualCeStageTerm (s : Finset (Sigma I)) (n : ℕ) :=
  boothStageTerm R (boothActualCeStageCells R X B s) n

def boothActualCeStageWordRead (n : ℕ) (f : I n →₀ R) : X.Q :=
  enc R X (n+1) ((boothCePrefixCoordinates R X B n).symm f)

def boothActualCeStageWord (s : Finset (Sigma I)) (n : ℕ)
    (x : boothActualCeStageTerm R X B s n) : X.Q :=
  boothActualCeStageWordRead R X B n x.val

theorem boothActualCeStageOfSupport (s : Finset (Sigma I)) (n : ℕ)
    (f : I n →₀ R) (hf : f.support.image (Sigma.mk n) ⊆ s) :
    f ∈ boothActualCeStageTerm R X B s n := by
  change (f.support : Set (I n)) ⊆ boothStageCells (boothActualCeStageCells R X B s) n
  intro j hj
  have h : (⟨n,j⟩ : Sigma I) ∈ s := hf (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
  exact boothBarFiniteStage_contains (boothStageDrows R (boothCeCoordinateD R X B)) s h

theorem boothActualCeStageRefineSeed (s t : Finset (Sigma I)) :
    boothActualCeStageCells R X B s ⊆
      boothActualCeStageCells R X B (boothActualCeStageCells R X B s ∪ t) := by
  intro i hi
  exact boothBarFiniteStage_contains (boothStageDrows R (boothCeCoordinateD R X B))
    (boothActualCeStageCells R X B s ∪ t) (Finset.mem_union.mpr (Or.inl hi))

theorem boothActualCeStageTerm_bounded (s : Finset (Sigma I)) (n : ℕ)
    (h : (boothActualCeStageCells R X B s).sup Sigma.fst < n)
    (x : boothActualCeStageTerm R X B s n) : x = 0 :=
  boothStageTerm_eq_zero_above R (boothActualCeStageCells R X B s) n h x

theorem boothActualCeStageWord_covers (n : ℕ) (x : Term k R (N R X) (n+1)) :
    ∃ s : Finset (Sigma I), ∃ z : boothActualCeStageTerm R X B s n,
      boothActualCeStageWord R X B s n z = enc R X (n+1) x := by
  let f : I n →₀ R := boothCePrefixCoordinates R X B n x
  let s : Finset (Sigma I) := f.support.image (Sigma.mk n)
  have hf : f ∈ boothActualCeStageTerm R X B s n :=
    boothActualCeStageOfSupport R X B s n f (fun _ hi => hi)
  refine ⟨s,⟨f,hf⟩,?_⟩
  exact congrArg (fun y : Term k R (N R X) (n+1) => enc R X (n+1) y)
    ((boothCePrefixCoordinates R X B n).symm_apply_apply x)

#print axioms boothActualCeStageOfSupport
#print axioms boothActualCeStageRefineSeed
#print axioms boothActualCeStageTerm_bounded
#print axioms boothActualCeStageWord_covers
end HigherReconstruction.PCTensor.Words
end
