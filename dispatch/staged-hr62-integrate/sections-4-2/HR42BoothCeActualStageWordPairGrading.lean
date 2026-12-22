import HigherReconstruction.HR42BoothCeEventualFiniteWordPair
import HigherReconstruction.JTSource

/-! The two entries of a genuine finite-stage pair are in cohomological
degrees -(n+1) and -n in the original algebraic h-quotient. Its own graded
differential (including the augmentation case n=0) is the second read. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar PCDual.Joint
open HigherReconstruction.CompletedBarUnitInsertion
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) {I : ℕ → Type u} [∀ n, DecidableEq (I n)] [DecidableEq (Sigma I)]
    (B : ∀ n, Module.Basis (I n) k (Term k R (N R X) n))

theorem boothActualCeStageWordPair_original_grading
    (s : Finset (Sigma I)) (n : ℕ) (x : boothActualCeStageTerm R X B s n) :
    (boothActualCeStageWordPair R X B s n x).1 ∈ (Source.dg X).gr.C (-((n+1 : ℕ) : ℤ)) ∧
      (boothActualCeStageWordPair R X B s n x).2 ∈ (Source.dg X).gr.C (-(n : ℤ)) ∧
      (boothActualCeStageWordPair R X B s n x).2 =
        (Source.dg X).gr.d (boothActualCeStageWordPair R X B s n x).1 := by
  have hx : boothActualCeStageWord R X B s n x ∈ Source.part X (-((n+1 : ℕ) : ℤ)) := by
    rw [Source.negative]
    exact (boothActualCeStageWord_fixed R X B s n x).1
  have hd : X.d (boothActualCeStageWord R X B s n x) ∈
      Source.part X (-((n+1 : ℕ) : ℤ) + 1) :=
    (Source.grade X).shift hx
  have he : -((n+1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
  rw [he] at hd
  have hr := boothActualCeStageDifferentialWord_read R X B s n x
  refine ⟨hx, ?_, hr⟩
  change boothActualCeStageDifferentialWord R X B s n x ∈ Source.part X (-(n : ℤ))
  rw [hr]
  exact hd

#print axioms boothActualCeStageWordPair_original_grading
end HigherReconstruction.PCTensor.Words
end
