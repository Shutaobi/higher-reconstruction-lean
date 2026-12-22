import HigherReconstruction.DiagonalBRTVActualQuartetShrinkStrictLegs31
import HigherReconstruction.DiagonalBRTVActualQuartetShrinkLiftedIncl31

/-! Both actual interior squares commute on every homogeneous
element, after raising only the Hom universe of the small image.
No ordinary or quasi-equivalence argument is used for this read. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
universe u
variable {k : Type u} [Field k]
variable {O : QuartetShrinkVertex31 → Type u}
variable {Seed : ∀ v, O v → O v → ℤ → Type u}
variable {l : O .word → O .common} {r : O .projective → O .common}
variable (D : ActualQuartetShrinkInputs31.{u,u+1} k O Seed l r)

def shrunkLiftedInclStrict31 (v : QuartetShrinkVertex31) :
    Table.StrictConeFunctor31 (liftTable (D.shrunkTable31 v)) (D.tab v) id where
  map := D.shrunkLiftedIncl31 v
  unit := D.shrunkIdent_read31 v
  comp := by
    intro A B C p q n e x y
    exact D.shrunkMul_read31 v e x.down y.down

theorem shrunkLiftedWordSquare31 {A B : O .word} (n : ℤ) (x : ((D.shrunkTable31 .word).hom A B).X n) :
    ((D.shrunkLiftedInclStrict31 .common).map (l A) (l B)).app n
        (ULift.up ((D.shrunkWordEdge31.map A B).app n x)) =
      (D.wordMap.map A B).app n
        (((D.shrunkLiftedInclStrict31 .word).map A B).app n (ULift.up x)) :=
  D.wordImageStableStrict31.shrunkApp_read31 A B n x

theorem shrunkLiftedProjectiveSquare31 {A B : O .projective} (n : ℤ)
    (x : ((D.shrunkTable31 .projective).hom A B).X n) :
    ((D.shrunkLiftedInclStrict31 .common).map (r A) (r B)).app n
        (ULift.up ((D.shrunkProjectiveEdge31.map A B).app n x)) =
      (D.projectiveMap.map A B).app n
        (((D.shrunkLiftedInclStrict31 .projective).map A B).app n (ULift.up x)) :=
  D.projectiveImageStableStrict31.shrunkApp_read31 A B n x

#print axioms shrunkLiftedInclStrict31
#print axioms shrunkLiftedWordSquare31
#print axioms shrunkLiftedProjectiveSquare31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
end
