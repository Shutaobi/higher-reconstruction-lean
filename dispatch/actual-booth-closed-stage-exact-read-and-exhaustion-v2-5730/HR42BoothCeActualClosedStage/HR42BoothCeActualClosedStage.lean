import HigherReconstruction.HR42BoothStageRestrictedDifferential
import HigherReconstruction.HR42BoothCePrefixCoordinates

/-! Apply the checked finite-support closure to the literal R-linear
rows of the original bar differential. The retained Ae in degree zero
is untouched and each augmentation and differential is read in the
same ordinary h-word quotient. -/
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

def boothActualCeStageD (s : Finset (Sigma I)) (n : ℕ) :
    boothActualCeStageTerm R X B s (n+1) →ₗ[R] boothActualCeStageTerm R X B s n :=
  boothStageRestrictedD R (boothCeCoordinateD R X B) s n

def boothActualCeStageAug (s : Finset (Sigma I)) :
    boothActualCeStageTerm R X B s 0 →ₗ[R] N R X :=
  (boothCeCoordinateAugmentation R X B).comp (boothActualCeStageTerm R X B s 0).subtype

def boothActualCeStageWord (s : Finset (Sigma I)) (n : ℕ)
    (x : boothActualCeStageTerm R X B s n) : X.Q :=
  enc R X (n+1) ((boothCePrefixCoordinates R X B n).symm x.val)

theorem boothActualCeStageD_read (s : Finset (Sigma I)) (n : ℕ)
    (x : boothActualCeStageTerm R X B s (n+1)) :
    boothActualCeStageWord R X B s n (boothActualCeStageD R X B s n x) =
      X.d (boothActualCeStageWord R X B s (n+1) x) := by
  let y : boothActualCeStageTerm R X B s n := boothActualCeStageD R X B s n x
  let read : (I n →₀ R) → X.Q :=
    fun z => enc R X (n+1) ((boothCePrefixCoordinates R X B n).symm z)
  have hy : y.val = boothCeCoordinateD R X B n x.val :=
    boothStageRestrictedD_val R (boothCeCoordinateD R X B) s n x
  calc
    _ = read y.val := rfl
    _ = read (boothCeCoordinateD R X B n x.val) := congrArg read hy
    _ = _ := boothCeCoordinateD_raw R X B n x.val

theorem boothActualCeStageAug_read (s : Finset (Sigma I))
    (x : boothActualCeStageTerm R X B s 0) :
    X.i (boothActualCeStageAug R X B s x).val = X.d (boothActualCeStageWord R X B s 0 x) :=
  boothCeCoordinateAugmentation_raw R X B x.val

theorem boothActualCeStageWord_fixed (s : Finset (Sigma I)) (n : ℕ)
    (x : boothActualCeStageTerm R X B s n) :
    boothActualCeStageWord R X B s n x ∈ X.piece (n+1) ∧
      boothActualCeStageWord R X B s n x * X.i X.e = boothActualCeStageWord R X B s n x :=
  ⟨enc_piece R X (n+1) _, enc_fix R X (n+1) _⟩

theorem boothActualCeStageTerm_bounded (s : Finset (Sigma I)) (n : ℕ)
    (h : (boothActualCeStageCells R X B s).sup Sigma.fst < n)
    (x : boothActualCeStageTerm R X B s n) : x = 0 :=
  boothStageTerm_eq_zero_above R (boothActualCeStageCells R X B s) n h x

theorem boothActualCeStageWord_covers (n : ℕ) (x : Term k R (N R X) (n+1)) :
    ∃ s : Finset (Sigma I), ∃ z : boothActualCeStageTerm R X B s n,
      boothActualCeStageWord R X B s n z = enc R X (n+1) x := by
  let f : I n →₀ R := boothCePrefixCoordinates R X B n x
  let s : Finset (Sigma I) := f.support.image (Sigma.mk n)
  have hf : f ∈ boothActualCeStageTerm R X B s n := by
    change (f.support : Set (I n)) ⊆ boothStageCells (boothActualCeStageCells R X B s) n
    intro j hj
    change (⟨n,j⟩ : Sigma I) ∈ boothBarFiniteStage
      (boothStageDrows R (boothCeCoordinateD R X B)) s
    exact boothBarFiniteStage_contains (boothStageDrows R (boothCeCoordinateD R X B)) s
      (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
  refine ⟨s,⟨f,hf⟩,?_⟩
  change enc R X (n+1) ((boothCePrefixCoordinates R X B n).symm
    (boothCePrefixCoordinates R X B n x)) = enc R X (n+1) x
  rw [LinearEquiv.symm_apply_apply]

#print axioms boothActualCeStageWord_covers
#print axioms boothActualCeStageD_read
#print axioms boothActualCeStageAug_read
#print axioms boothActualCeStageWord_fixed
#print axioms boothActualCeStageTerm_bounded
end HigherReconstruction.PCTensor.Words
end
