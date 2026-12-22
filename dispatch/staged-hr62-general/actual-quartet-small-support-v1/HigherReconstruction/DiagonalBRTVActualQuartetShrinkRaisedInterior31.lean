import HigherReconstruction.DiagonalBRTVActualQuartetShrinkLiftedSquares31
import HigherReconstruction.DiagonalBRTVActualQuartetRaiseStrict31
import HigherReconstruction.DiagonalBRTVActualQuartetChainCancel31

/-! For each actual small internal arrow, the original raw
comparison square is equality of chain maps. This transfers the
known quasi of the native arrow to the actual raised small arrow. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
open DiagonalTower DiagonalRight
universe u
variable {k : Type u} [Field k]
variable {O : QuartetShrinkVertex31 → Type u}
variable {Seed : ∀ v, O v → O v → ℤ → Type u}
variable {l : O .word → O .common} {r : O .projective → O .common}
variable (D : ActualQuartetShrinkInputs31.{u,u+1} k O Seed l r)

private theorem actualShrinkChainExt31 {A B : Cochain.{u,u+1} k} {f g : Chain A B}
    (h : ∀ n, f.app n = g.app n) : f = g := by
  rcases f with ⟨f,hf⟩
  rcases g with ⟨g,hg⟩
  have e : f = g := funext h
  subst g
  rfl

theorem raisedShrunkWordChainSquare31 (A B : O .word) :
    (D.shrunkLiftedIncl31 .common (l A) (l B)).comp
        ((raiseStrictFunctor31 D.shrunkWordEdge31).map A B) =
      (D.wordMap.map A B).comp (D.shrunkLiftedIncl31 .word A B) := by
  apply actualShrinkChainExt31
  intro n
  apply LinearMap.ext
  intro x
  exact D.shrunkLiftedWordSquare31 n x.down

theorem raisedShrunkProjectiveChainSquare31 (A B : O .projective) :
    (D.shrunkLiftedIncl31 .common (r A) (r B)).comp
        ((raiseStrictFunctor31 D.shrunkProjectiveEdge31).map A B) =
      (D.projectiveMap.map A B).comp (D.shrunkLiftedIncl31 .projective A B) := by
  apply actualShrinkChainExt31
  intro n
  apply LinearMap.ext
  intro x
  exact D.shrunkLiftedProjectiveSquare31 n x.down

theorem raisedShrunkWord_quasi31 (A B : O .word)
    (hw : Quasi (D.wordMap.map A B))
    (hA : Quasi (D.shrunkLiftedIncl31 .word A B))
    (hB : Quasi (D.shrunkLiftedIncl31 .common (l A) (l B))) :
    Quasi ((raiseStrictFunctor31 D.shrunkWordEdge31).map A B) := by
  refine actualChainQuasi_cancelTarget31 _ _ hB ?_
  rw [D.raisedShrunkWordChainSquare31]
  exact hw.comp hA

theorem raisedShrunkProjective_quasi31 (A B : O .projective)
    (hw : Quasi (D.projectiveMap.map A B))
    (hA : Quasi (D.shrunkLiftedIncl31 .projective A B))
    (hB : Quasi (D.shrunkLiftedIncl31 .common (r A) (r B))) :
    Quasi ((raiseStrictFunctor31 D.shrunkProjectiveEdge31).map A B) := by
  refine actualChainQuasi_cancelTarget31 _ _ hB ?_
  rw [D.raisedShrunkProjectiveChainSquare31]
  exact hw.comp hA

#print axioms raisedShrunkWordChainSquare31
#print axioms raisedShrunkProjectiveChainSquare31
#print axioms raisedShrunkWord_quasi31
#print axioms raisedShrunkProjective_quasi31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
end
