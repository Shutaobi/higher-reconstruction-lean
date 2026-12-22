import HigherReconstruction.HR42BoothCeActualStageChainCompose

/-! Eventual finite coverage in the original right-e word terms. A single
D-closed refinement contains the coefficients of every given word; its
own restricted D (or the same Ae augmentation) gives the differential.
The two literal reads persist under the actual chain transitions. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) {I : ℕ → Type u} [∀ n, DecidableEq (I n)] [DecidableEq (Sigma I)]
    (B : ∀ n, Module.Basis (I n) k (Term k R (N R X) n))

/-- Read the actual differential term of a stage word in the original Q. -/
def boothActualCeStageDifferentialWord (s : Finset (Sigma I)) :
    (n : ℕ) → boothActualCeStageTerm R X B s n → X.Q
  | 0, x => X.i (boothActualCeStageAug R X B s x).val
  | n+1, x => boothActualCeStageWord R X B s n (boothActualCeStageD R X B s n x)

theorem boothActualCeStageDifferentialWord_read
    (s : Finset (Sigma I)) (n : ℕ) (x : boothActualCeStageTerm R X B s n) :
    boothActualCeStageDifferentialWord R X B s n x =
      X.d (boothActualCeStageWord R X B s n x) := by
  cases n with
  | zero => exact boothActualCeStageAug_read R X B s x
  | succ n => exact boothActualCeStageD_read R X B s n x

def boothActualCeStageWordPair (s : Finset (Sigma I)) (n : ℕ)
    (x : boothActualCeStageTerm R X B s n) : X.Q × X.Q :=
  (boothActualCeStageWord R X B s n x, boothActualCeStageDifferentialWord R X B s n x)

theorem boothActualCeStageWordPair_chainInclusion
    {s t : Finset (Sigma I)}
    (h : boothActualCeStageCells R X B s ⊆ boothActualCeStageCells R X B t)
    (n : ℕ) (x : boothActualCeStageTerm R X B s n) :
    boothActualCeStageWordPair R X B t n
      ((boothActualCeStageChainInclusion R X B (s:=s) (t:=t) h).f n x) =
      boothActualCeStageWordPair R X B s n x := by
  let x' : boothActualCeStageTerm R X B t n :=
    (boothActualCeStageChainInclusion R X B (s:=s) (t:=t) h).f n x
  have h₁ : boothActualCeStageWord R X B t n x' = boothActualCeStageWord R X B s n x :=
    boothActualCeStageInclusion_word R X B (s:=s) (t:=t) h n x
  exact Prod.ext h₁ ((boothActualCeStageDifferentialWord_read R X B t n x').trans
    ((congrArg (fun w : X.Q => X.d w) h₁).trans
      (boothActualCeStageDifferentialWord_read R X B s n x).symm))

theorem boothActualCeStageWordPair_chainCompose
    {s t v : Finset (Sigma I)}
    (h : boothActualCeStageCells R X B s ⊆ boothActualCeStageCells R X B t)
    (j : boothActualCeStageCells R X B t ⊆ boothActualCeStageCells R X B v)
    (n : ℕ) (x : boothActualCeStageTerm R X B s n) :
    boothActualCeStageWordPair R X B v n
      ((boothActualCeStageChainCompose R X B (s:=s) (t:=t) (v:=v) h j).f n x) =
      boothActualCeStageWordPair R X B s n x := by
  let read (F : CompletedBarAugmentedCone.ChainMap
      (fun i => ↥(boothActualCeStageTerm R X B s i))
      (fun i => ↥(boothActualCeStageTerm R X B v i))
      (boothActualCeStageD R X B s) (boothActualCeStageD R X B v)) :=
    boothActualCeStageWordPair R X B v n (F.f n x)
  exact (congrArg read (boothActualCeStageChainCompose_eq_inclusion R X B
    (s:=s) (t:=t) (v:=v) h j)).trans
      (boothActualCeStageWordPair_chainInclusion R X B (s:=s) (t:=v) (fun _ hi => j (h hi)) n x)

/-- From any initial stage, one finite refinement receives a finite
family of original words, all their original differentials, and
the same reads in every further actual refinement. -/
theorem boothActualCeStage_eventualFiniteWordPair
    (hc : Function.Bijective (scalar R X)) (s : Finset (Sigma I))
    {A : Type u} [Fintype A] (g : A → ℕ)
    (z : ∀ a, ↥(X.piece (g a+1) ⊓ boothCeRightFixed X)) :
    ∃ t : Finset (Sigma I), boothActualCeStageCells R X B s ⊆ boothActualCeStageCells R X B t ∧
      ∀ a, ∃ x : boothActualCeStageTerm R X B t (g a),
        ∀ (v : Finset (Sigma I)) (h : boothActualCeStageCells R X B t ⊆ boothActualCeStageCells R X B v),
          boothActualCeStageWordPair R X B v (g a)
            ((boothActualCeStageChainInclusion R X B (s:=t) (t:=v) h).f (g a) x) =
              ((z a).val, X.d (z a).val) := by
  let w (a : A) : Term k R (N R X) (g a+1) :=
    (boothCePositiveTermEquiv R X hc (g a)).symm (z a)
  let f (a : A) : I (g a) →₀ R := boothCePrefixCoordinates R X B (g a) (w a)
  let seeds : Finset (Sigma I) :=
    Finset.univ.biUnion (fun a : A => (f a).support.image (Sigma.mk (g a)))
  let t : Finset (Sigma I) := boothActualCeStageCells R X B s ∪ seeds
  refine ⟨t, boothActualCeStageRefineSeed R X B s seeds, ?_⟩
  intro a
  have hf : (f a).support.image (Sigma.mk (g a)) ⊆ t := by
    intro p hp
    have hp' : p ∈ seeds := Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hp⟩
    exact Finset.mem_union.mpr (Or.inr hp')
  let x : boothActualCeStageTerm R X B t (g a) :=
    ⟨f a, boothActualCeStageOfSupport R X B t (g a) (f a) hf⟩
  have hread : boothActualCeStageWord R X B t (g a) x = (z a).val := by
    calc
      _ = enc R X (g a+1) (w a) :=
        congrArg (fun y : Term k R (N R X) (g a+1) => enc R X (g a+1) y)
          ((boothCePrefixCoordinates R X B (g a)).symm_apply_apply (w a))
      _ = _ := (boothCePositiveTermEquiv_val R X hc (g a) (w a)).symm.trans
        (congrArg Subtype.val ((boothCePositiveTermEquiv R X hc (g a)).apply_symm_apply (z a)))
  refine ⟨x, fun v h => (boothActualCeStageWordPair_chainInclusion R X B (s:=t) (t:=v) h (g a) x).trans ?_⟩
  exact Prod.ext hread ((boothActualCeStageDifferentialWord_read R X B t (g a) x).trans
    (congrArg (fun y : X.Q => X.d y) hread))

#print axioms boothActualCeStageDifferentialWord_read
#print axioms boothActualCeStageWordPair_chainInclusion
#print axioms boothActualCeStageWordPair_chainCompose
#print axioms boothActualCeStage_eventualFiniteWordPair
end HigherReconstruction.PCTensor.Words
end
