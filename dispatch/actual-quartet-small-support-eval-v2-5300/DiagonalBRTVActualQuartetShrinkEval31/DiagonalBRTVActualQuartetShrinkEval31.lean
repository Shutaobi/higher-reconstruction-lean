import HigherReconstruction.DiagonalBRTVActualQuartetShrinkSyntax31
import HigherReconstruction.DiagonalBRTVStrictMarkedConePush31

/-! Interpret the small syntax in the given *actual* dg tables.
The two strict maps enter literally through their native component
chain maps. The predecessor chooses a real preimage when that specific
ambient element is a boundary; its default value proves nothing. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
universe u g
variable {k : Type u} [Field k]
variable {O : QuartetShrinkVertex31 → Type u}
variable {Seed : ∀ v, O v → O v → ℤ → Type u}
variable {l : O .word → O .common} {r : O .projective → O .common}

structure ActualQuartetShrinkInputs31 (k : Type u) [Field k]
    (O : QuartetShrinkVertex31 → Type u) (Seed : ∀ v, O v → O v → ℤ → Type u)
    (l : O .word → O .common) (r : O .projective → O .common) where
  tab : ∀ v, Table.{u,g,u} k (O v)
  wordMap : Table.StrictConeFunctor31 (tab .word) (tab .common) l
  projectiveMap : Table.StrictConeFunctor31 (tab .projective) (tab .common) r
  seed : ∀ {v A B n}, Seed v A B n → ((tab v).hom A B).X n

namespace ActualQuartetShrinkInputs31
variable (D : ActualQuartetShrinkInputs31.{u,g} k O Seed l r)
abbrev raw31 (v : QuartetShrinkVertex31) (A B : O v) (n : ℤ) :=
  ((D.tab v).hom A B).X n

def regrade31 {v} {A B : O v} {p q : ℤ} (h : p = q) (x : D.raw31 v A B p) :
    D.raw31 v A B q :=
  h ▸ x

def preimage31 {v} {A B : O v} (n : ℤ) (x : D.raw31 v A B (n+1)) : D.raw31 v A B n := by
  classical
  exact if h : ∃ y : D.raw31 v A B n, ((D.tab v).hom A B).d n y = x then Classical.choose h else 0

theorem preimage_d31 {v} {A B : O v} (n : ℤ) (x : D.raw31 v A B (n+1))
    (h : ∃ y : D.raw31 v A B n, ((D.tab v).hom A B).d n y = x) :
    ((D.tab v).hom A B).d n (D.preimage31 n x) = x := by
  classical
  unfold preimage31
  rw [dif_pos h]
  exact Classical.choose_spec h

def eval31 (D : ActualQuartetShrinkInputs31.{u,g} k O Seed l r) : ∀ {v} {A B : O v} {n},
    QuartetShrinkExpr31 k O Seed l r v A B n → D.raw31 v A B n
  | _, _, _, _, .generator s => D.seed s
  | _, _, _, _, .zeroExpr => 0
  | _, _, _, _, .addExpr x y => eval31 D x + eval31 D y
  | _, _, _, _, .smulExpr a x => a • eval31 D x
  | v, A, _, _, .unitExpr => (D.tab v).id A
  | v, A, B, _, .differential x => ((D.tab v).hom A B).d _ (eval31 D x)
  | v, _, _, _, .composite x y => (D.tab v).m rfl (eval31 D x) (eval31 D y)
  | _, _, _, _, .regrade h x => D.regrade31 h (eval31 D x)
  | _, _, _, _, .predecessor x => D.preimage31 _ (eval31 D x)
  | _, _, _, _, .wordEdge x => (D.wordMap.map _ _).app _ (eval31 D x)
  | _, _, _, _, .projectiveEdge x => (D.projectiveMap.map _ _).app _ (eval31 D x)

#print axioms ActualQuartetShrinkInputs31.preimage_d31
#print axioms ActualQuartetShrinkInputs31.eval31
end ActualQuartetShrinkInputs31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
