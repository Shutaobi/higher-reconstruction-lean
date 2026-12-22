import HigherReconstruction.HR42BoothCeActualClosedStage
import HigherReconstruction.HR42BoothCeBarPrefixHomotopyIdentity
import HigherReconstruction.HR42BoothCeExactConeReadback

/-! On a genuine closed stage, the exact original positive prepend
of a bottom word belongs to a finite closed refinement containing
the original stage. The missing augmentation contributes precisely
H₀D₀, not zero. This is a pointwise old-bar refinement, not a claim
that an arbitrary finite stage is invariant under h. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) {I : ℕ → Type u} [∀ n, DecidableEq (I n)] [DecidableEq (Sigma I)]
    (B : ∀ n, Module.Basis (I n) k (Term k R (N R X) n))

open scoped TensorProduct

theorem boothActualCeStageBottomPrepend_defect
    (hc : Function.Bijective (scalar R X)) (s : Finset (Sigma I))
    (x : boothActualCeStageTerm R X B s 0) :
    ∃ t : Finset (Sigma I), boothActualCeStageCells R X B s ⊆ boothActualCeStageCells R X B t ∧
      ∃ y : boothActualCeStageTerm R X B t 1,
        boothActualCeStageWord R X B t 1 y = X.hc * boothActualCeStageWord R X B s 0 x ∧
        boothActualCeStageWord R X B t 0 (boothActualCeStageD R X B t 0 y) +
          X.hc * X.i (boothActualCeStageAug R X B s x).val =
            X.i X.e * boothActualCeStageWord R X B s 0 x := by
  let p : Term k R (N R X) 1 := (boothCePrefixCoordinates R X B 0).symm x.val
  let H : Term k R (N R X) 2 := boothCePrepend R X hc 1 p
  let f : I 1 →₀ R := boothCePrefixCoordinates R X B 1 H
  let t₀ : Finset (Sigma I) := f.support.image (Sigma.mk 1)
  let t : Finset (Sigma I) := boothActualCeStageCells R X B s ∪ t₀
  have hf : f ∈ boothActualCeStageTerm R X B t 1 :=
    boothActualCeStageOfSupport R X B t 1 f (fun _ hi => Finset.mem_union.mpr (Or.inr hi))
  let y : boothActualCeStageTerm R X B t 1 := ⟨f,hf⟩
  have hy : boothActualCeStageWord R X B t 1 y = enc R X 2 H :=
    congrArg (fun z : Term k R (N R X) 2 => enc R X 2 z)
      ((boothCePrefixCoordinates R X B 1).symm_apply_apply H)
  refine ⟨t, boothActualCeStageRefineSeed R X B s t₀, y,
    hy.trans (boothCePrepend_read R X hc 1 p), ?_⟩
  let j : Term k R (N R X) 1 :=
    eL R X ⊗ₜ[k] boothCeColumnScalarRead R X hc (boothActualCeStageAug R X B s x)
  have hd : boothActualCeStageWord R X B t 0 (boothActualCeStageD R X B t 0 y) =
      enc R X 1 (D k R (N R X) 1 H) :=
    (boothActualCeStageD_read R X B t 0 y).trans
      ((congrArg (fun q : X.Q => X.d q) hy).trans (d_enc R X 1 H))
  have hj : enc R X 1 j = X.hc * X.i (boothActualCeStageAug R X B s x).val :=
    boothCeStandardConeInitialH_word R X hc (boothActualCeStageAug R X B s x)
  have hcancel : D k R (N R X) 1 H + j = boothCeLeftE R X 1 p :=
    boothCeUnaugmentedPrepend_bottom R X hc p
  calc
    _ = enc R X 1 (D k R (N R X) 1 H) + enc R X 1 j := congrArg₂ (· + ·) hd hj.symm
    _ = enc R X 1 (D k R (N R X) 1 H + j) := (map_add (enc R X 1) _ _).symm
    _ = enc R X 1 (boothCeLeftE R X 1 p) := congrArg
      (fun z : Term k R (N R X) 1 => enc R X 1 z) hcancel
    _ = _ := boothCeLeftE_word R X 1 p

#print axioms boothActualCeStageBottomPrepend_defect
end HigherReconstruction.PCTensor.Words
end
