import HigherReconstruction.DiagonalBRTVActualQuartetShrinkTable31

/-! Restrict the two original strict edges, with target objects
literally those in the small syntax. The map of an arbitrary
small homogeneous input reads the original dg linear component. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
open DiagonalRight DiagonalTower
universe u g
variable {k : Type u} [Field k]
variable {O : QuartetShrinkVertex31 → Type u}
variable {Seed : ∀ v, O v → O v → ℤ → Type u}
variable {l : O .word → O .common} {r : O .projective → O .common}
variable (D : ActualQuartetShrinkInputs31.{u,g} k O Seed l r)

structure ImageStableStrict31 {v w : QuartetShrinkVertex31} (j : O v → O w) where
  raw : Table.StrictConeFunctor31 (D.tab v) (D.tab w) j
  preserved : ∀ {A B n} {x : D.raw31 v A B n}, x ∈ D.image31 v A B n →
    (raw.map A B).app n x ∈ D.image31 w (j A) (j B) n

def wordImageStableStrict31 : D.ImageStableStrict31 l :=
  ⟨D.wordMap,fun e => D.image31_word e⟩

def projectiveImageStableStrict31 : D.ImageStableStrict31 r :=
  ⟨D.projectiveMap,fun e => D.image31_projective e⟩

namespace ImageStableStrict31
variable {D} {v w : QuartetShrinkVertex31} {j : O v → O w}
variable (G : D.ImageStableStrict31 j)

def restrictImageApp31 (A B : O v) (n : ℤ) :
    ↥(D.image31 v A B n) →ₗ[k] ↥(D.image31 w (j A) (j B) n) where
  toFun x := ⟨(G.raw.map A B).app n x.val,G.preserved x.property⟩
  map_add' x y := Subtype.ext (map_add ((G.raw.map A B).app n) x.val y.val)
  map_smul' a x := Subtype.ext (map_smul ((G.raw.map A B).app n) a x.val)

def shrunkApp31 (A B : O v) (n : ℤ) :
    D.shrunkGrade31 v A B n →ₗ[k] D.shrunkGrade31 w (j A) (j B) n :=
  (D.shrunkGrade_imageEquiv31 w (j A) (j B) n).symm.toLinearMap.comp
    ((G.restrictImageApp31 A B n).comp (D.shrunkGrade_imageEquiv31 v A B n).toLinearMap)

theorem shrunkApp_read31 (A B : O v) (n : ℤ) (x : D.shrunkGrade31 v A B n) :
    D.shrunkGradeIncl31 w (j A) (j B) n (G.shrunkApp31 A B n x) =
      (G.raw.map A B).app n (D.shrunkGradeIncl31 v A B n x) :=
  congrArg Subtype.val ((D.shrunkGrade_imageEquiv31 w (j A) (j B) n).apply_symm_apply
    (G.restrictImageApp31 A B n (D.shrunkGrade_imageEquiv31 v A B n x)))

def shrunkChain31 (A B : O v) :
    Chain (D.shrunkCochain31 v A B) (D.shrunkCochain31 w (j A) (j B)) where
  app := G.shrunkApp31 A B
  comm n x := by
    apply D.shrunkGradeIncl_injective31 w (j A) (j B) (n+1)
    have hl := (D.shrunkCochain_read31 w (j A) (j B) n (G.shrunkApp31 A B n x)).trans
      (congrArg (((D.tab w).hom (j A) (j B)).d n) (G.shrunkApp_read31 A B n x))
    have hr := (G.shrunkApp_read31 A B (n+1) ((D.shrunkCochain31 v A B).d n x)).trans
      (congrArg ((G.raw.map A B).app (n+1)) (D.shrunkCochain_read31 v A B n x))
    exact hl.trans (((G.raw.map A B).comm n (D.shrunkGradeIncl31 v A B n x)).trans hr.symm)

def shrunkStrict31 : Table.StrictConeFunctor31 (D.shrunkTable31 v) (D.shrunkTable31 w) j where
  map := G.shrunkChain31
  unit A := by
    apply D.shrunkGradeIncl_injective31 w (j A) (j A) 0
    change D.shrunkGradeIncl31 w (j A) (j A) 0 (G.shrunkApp31 A A 0 (D.shrunkIdent31 v A)) =
      D.shrunkGradeIncl31 w (j A) (j A) 0 (D.shrunkIdent31 w (j A))
    rw [G.shrunkApp_read31, D.shrunkIdent_read31, D.shrunkIdent_read31]
    exact G.raw.unit A
  comp := by
    intro A B C p q n e x y
    apply D.shrunkGradeIncl_injective31 w (j A) (j C) n
    change D.shrunkGradeIncl31 w (j A) (j C) n (G.shrunkApp31 A C n (D.shrunkMul31 v e x y)) =
      D.shrunkGradeIncl31 w (j A) (j C) n (D.shrunkMul31 w e
        (G.shrunkApp31 B C p x) (G.shrunkApp31 A B q y))
    simp only [G.shrunkApp_read31, D.shrunkMul_read31]
    exact G.raw.comp e (D.shrunkGradeIncl31 v B C p x) (D.shrunkGradeIncl31 v A B q y)

#print axioms shrunkApp_read31
#print axioms shrunkStrict31
end ImageStableStrict31

abbrev shrunkWordEdge31 : Table.StrictConeFunctor31 (D.shrunkTable31 .word) (D.shrunkTable31 .common) l :=
  D.wordImageStableStrict31.shrunkStrict31

abbrev shrunkProjectiveEdge31 :
    Table.StrictConeFunctor31 (D.shrunkTable31 .projective) (D.shrunkTable31 .common) r :=
  D.projectiveImageStableStrict31.shrunkStrict31

#print axioms shrunkWordEdge31
#print axioms shrunkProjectiveEdge31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
end
