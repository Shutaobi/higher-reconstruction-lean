import HigherReconstruction.HR42BoothCeActualClosedStageCarrier

/-! Exact D and augmentation on the already typed actual stage
carrier. The differential read goes through one fixed function on
the Finsupp values, not through a large definitional conversion. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) {I : ℕ → Type u} [∀ n, DecidableEq (I n)] [DecidableEq (Sigma I)]
    (B : ∀ n, Module.Basis (I n) k (Term k R (N R X) n))


def boothActualCeStageD (s : Finset (Sigma I)) (n : ℕ) :
    boothActualCeStageTerm R X B s (n+1) →ₗ[R] boothActualCeStageTerm R X B s n :=
  boothStageRestrictedD R (boothCeCoordinateD R X B) s n

def boothActualCeStageAug (s : Finset (Sigma I)) :
    boothActualCeStageTerm R X B s 0 →ₗ[R] N R X :=
  (boothCeCoordinateAugmentation R X B).comp (boothActualCeStageTerm R X B s 0).subtype

theorem boothActualCeStageD_read (s : Finset (Sigma I)) (n : ℕ)
    (x : boothActualCeStageTerm R X B s (n+1)) :
    boothActualCeStageWord R X B s n (boothActualCeStageD R X B s n x) =
      X.d (boothActualCeStageWord R X B s (n+1) x) := by
  have hval : (boothActualCeStageD R X B s n x).val = boothCeCoordinateD R X B n x.val :=
    boothStageRestrictedD_val R (boothCeCoordinateD R X B) s n x
  have hread : boothActualCeStageWordRead R X B n (boothCeCoordinateD R X B n x.val) =
      X.d (boothActualCeStageWordRead R X B (n+1) x.val) :=
    boothCeCoordinateD_raw R X B n x.val
  exact (congrArg (boothActualCeStageWordRead R X B n) hval).trans hread

theorem boothActualCeStageAug_read (s : Finset (Sigma I))
    (x : boothActualCeStageTerm R X B s 0) :
    X.i (boothActualCeStageAug R X B s x).val = X.d (boothActualCeStageWord R X B s 0 x) :=
  boothCeCoordinateAugmentation_raw R X B x.val

theorem boothActualCeStageWord_fixed (s : Finset (Sigma I)) (n : ℕ)
    (x : boothActualCeStageTerm R X B s n) :
    boothActualCeStageWord R X B s n x ∈ X.piece (n+1) ∧
      boothActualCeStageWord R X B s n x * X.i X.e = boothActualCeStageWord R X B s n x :=
  ⟨enc_piece R X (n+1) ((boothCePrefixCoordinates R X B n).symm x.val),
    enc_fix R X (n+1) ((boothCePrefixCoordinates R X B n).symm x.val)⟩

#print axioms boothActualCeStageD_read
#print axioms boothActualCeStageAug_read
#print axioms boothActualCeStageWord_fixed
end HigherReconstruction.PCTensor.Words
end
