import Mathlib.Data.Int.Basic

/-! A small, graded syntax for the *three* intermediate vertices
of the actual BRTV quartet. In particular there are two different
strict edges into the common target, no formal inverse edges.
A predecessor expression requests an actual boundary preimage
if one exists; there is no equation saying that it always exists.
The semantic evaluation into the original three tables is separate. -/
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
universe u

inductive QuartetShrinkVertex31
  | word
  | common
  | projective

inductive QuartetShrinkExpr31 (k : Type u)
    (Label : QuartetShrinkVertex31 → Type u)
    (Seed : ∀ v, Label v → Label v → ℤ → Type u)
    (wordObj : Label .word → Label .common)
    (projObj : Label .projective → Label .common) :
    ∀ v, Label v → Label v → ℤ → Type u
  | generator {v A B n} : Seed v A B n → QuartetShrinkExpr31 k Label Seed wordObj projObj v A B n
  | zeroExpr {v A B n} : QuartetShrinkExpr31 k Label Seed wordObj projObj v A B n
  | addExpr {v A B n} : QuartetShrinkExpr31 k Label Seed wordObj projObj v A B n →
      QuartetShrinkExpr31 k Label Seed wordObj projObj v A B n →
      QuartetShrinkExpr31 k Label Seed wordObj projObj v A B n
  | smulExpr {v A B n} : k → QuartetShrinkExpr31 k Label Seed wordObj projObj v A B n →
      QuartetShrinkExpr31 k Label Seed wordObj projObj v A B n
  | unitExpr {v A} : QuartetShrinkExpr31 k Label Seed wordObj projObj v A A 0
  | differential {v A B n} : QuartetShrinkExpr31 k Label Seed wordObj projObj v A B n →
      QuartetShrinkExpr31 k Label Seed wordObj projObj v A B (n+1)
  | composite {v A B C p q} : QuartetShrinkExpr31 k Label Seed wordObj projObj v B C q →
      QuartetShrinkExpr31 k Label Seed wordObj projObj v A B p →
      QuartetShrinkExpr31 k Label Seed wordObj projObj v A C (q+p)
  | regrade {v A B p q} : p = q → QuartetShrinkExpr31 k Label Seed wordObj projObj v A B p →
      QuartetShrinkExpr31 k Label Seed wordObj projObj v A B q
  | predecessor {v A B n} : QuartetShrinkExpr31 k Label Seed wordObj projObj v A B (n+1) →
      QuartetShrinkExpr31 k Label Seed wordObj projObj v A B n
  | wordEdge {A B n} : QuartetShrinkExpr31 k Label Seed wordObj projObj .word A B n →
      QuartetShrinkExpr31 k Label Seed wordObj projObj .common (wordObj A) (wordObj B) n
  | projectiveEdge {A B n} :
      QuartetShrinkExpr31 k Label Seed wordObj projObj .projective A B n →
      QuartetShrinkExpr31 k Label Seed wordObj projObj .common (projObj A) (projObj B) n

#print axioms QuartetShrinkExpr31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
