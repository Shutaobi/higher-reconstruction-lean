import HigherReconstruction.HR42BoothCeActualStageWordPairGrading
import HigherReconstruction.HR42BoothCeConcreteStageUnionWordPair

/-! The degree-changing maps on the concrete quotient of actual
stage representatives, including the original retained Ae at
degree zero. Comparison is with d on the original algebraic Q. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar PCDual.Joint
open HigherReconstruction.CompletedBarUnitInsertion
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) {I : ℕ → Type u} [∀ n, DecidableEq (I n)] [DecidableEq (Sigma I)]
    (B : ∀ n, Module.Basis (I n) k (Term k R (N R X) n))

def boothActualCeStageUnionD (n : ℕ) :
    boothActualCeStageUnion R X B (n+1) → boothActualCeStageUnion R X B n :=
  Quotient.lift (fun p : boothActualCeStageRepresentative R X B (n+1) =>
    boothActualCeStageUnionOf R X B n p.1 (boothActualCeStageD R X B p.1 n p.2)) (by
      intro x y e
      change boothActualCeStageEventuallyEqual R X B (n+1) x y at e
      have h := (boothActualCeStageEventuallyEqual_coords R X B (n+1) x y).mp e
      have hx : (boothActualCeStageD R X B x.1 n x.2).val =
          boothCeCoordinateD R X B n x.2.val :=
        boothStageRestrictedD_val R (boothCeCoordinateD R X B) x.1 n x.2
      have hy : (boothActualCeStageD R X B y.1 n y.2).val =
          boothCeCoordinateD R X B n y.2.val :=
        boothStageRestrictedD_val R (boothCeCoordinateD R X B) y.1 n y.2
      exact (boothActualCeStageUnionOf_eq_iff_coords R X B n _ _).mpr
        (hx.trans ((congrArg (fun f : I (n+1) →₀ R => boothCeCoordinateD R X B n f) h).trans hy.symm)))

def boothActualCeStageUnionAug : boothActualCeStageUnion R X B 0 → N R X :=
  Quotient.lift (fun p : boothActualCeStageRepresentative R X B 0 =>
    boothActualCeStageAug R X B p.1 p.2) (by
      intro x y e
      change boothActualCeStageEventuallyEqual R X B 0 x y at e
      exact congrArg (fun f : I 0 →₀ R => boothCeCoordinateAugmentation R X B f)
        ((boothActualCeStageEventuallyEqual_coords R X B 0 x y).mp e))

theorem boothActualCeStageUnion_original_grading (n : ℕ) (x : boothActualCeStageUnion R X B n) :
    (boothActualCeStageUnionWordPair R X B n x).1 ∈ (Source.dg X).gr.C (-((n+1 : ℕ) : ℤ)) ∧
      (boothActualCeStageUnionWordPair R X B n x).2 ∈ (Source.dg X).gr.C (-(n : ℤ)) ∧
      (boothActualCeStageUnionWordPair R X B n x).2 =
        (Source.dg X).gr.d (boothActualCeStageUnionWordPair R X B n x).1 := by
  refine Quotient.inductionOn x ?_
  intro p
  exact boothActualCeStageWordPair_original_grading R X B p.1 n p.2

theorem boothActualCeStageUnionD_original (n : ℕ) (x : boothActualCeStageUnion R X B (n+1)) :
    boothActualCeStageUnionWordPair R X B n (boothActualCeStageUnionD R X B n x) =
      ((Source.dg X).gr.d (boothActualCeStageUnionWordPair R X B (n+1) x).1, 0) := by
  refine Quotient.inductionOn x ?_
  intro p
  let y := boothActualCeStageD R X B p.1 n p.2
  have h := boothActualCeStageD_read R X B p.1 n p.2
  exact Prod.ext h ((boothActualCeStageDifferentialWord_read R X B p.1 n y).trans
    ((congrArg (fun w : X.Q => X.d w) h).trans (X.d_sq _)))

theorem boothActualCeStageUnionAug_original (x : boothActualCeStageUnion R X B 0) :
    X.i (boothActualCeStageUnionAug R X B x).val =
      (Source.dg X).gr.d (boothActualCeStageUnionWordPair R X B 0 x).1 := by
  refine Quotient.inductionOn x ?_
  intro p
  exact boothActualCeStageAug_read R X B p.1 p.2

#print axioms boothActualCeStageUnion_original_grading
#print axioms boothActualCeStageUnionD_original
#print axioms boothActualCeStageUnionAug_original
end HigherReconstruction.PCTensor.Words
end
