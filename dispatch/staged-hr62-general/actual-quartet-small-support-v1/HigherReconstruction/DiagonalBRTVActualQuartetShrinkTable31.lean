import HigherReconstruction.DiagonalBRTVActualQuartetShrinkMultiplication31

/-! Actual small Hom tables with all the original operations. The
same degreewise inclusion reflects every raw dg law, including
the true signed Leibniz rule on arbitrary homogeneous morphisms. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
universe u g
variable {k : Type u} [Field k]
variable {O : QuartetShrinkVertex31 → Type u}
variable {Seed : ∀ v, O v → O v → ℤ → Type u}
variable {l : O .word → O .common} {r : O .projective → O .common}
variable (D : ActualQuartetShrinkInputs31.{u,g} k O Seed l r)
variable (v : QuartetShrinkVertex31)

def shrunkTable31 : Table.{u,u,u} k (O v) where
  hom := D.shrunkCochain31 v
  id := D.shrunkIdent31 v
  m := D.shrunkMul31 v
  closed A := by
    apply D.shrunkGradeIncl_injective31 v A A 1
    rw [map_zero, D.shrunkCochain_read31, D.shrunkIdent_read31]
    exact (D.tab v).closed A
  unit x := by
    constructor
    · apply D.shrunkGradeIncl_injective31 v _ _ _
      rw [D.shrunkMul_read31, D.shrunkIdent_read31]
      exact ((D.tab v).unit (D.shrunkGradeIncl31 v _ _ _ x)).1
    · apply D.shrunkGradeIncl_injective31 v _ _ _
      rw [D.shrunkMul_read31, D.shrunkIdent_read31]
      exact ((D.tab v).unit (D.shrunkGradeIncl31 v _ _ _ x)).2
  assoc e h x y z := by
    apply D.shrunkGradeIncl_injective31 v _ _ _
    simp only [D.shrunkMul_read31]
    exact (D.tab v).assoc e h (D.shrunkGradeIncl31 v _ _ _ x)
      (D.shrunkGradeIncl31 v _ _ _ y) (D.shrunkGradeIncl31 v _ _ _ z)
  leibniz := by
    intro A B C p q n e x y
    apply D.shrunkGradeIncl_injective31 v A C (n+1)
    simp only [D.shrunkCochain_read31, D.shrunkMul_read31, map_add, D.shrunkTwist_read31]
    exact (D.tab v).leibniz e (D.shrunkGradeIncl31 v B C p x) (D.shrunkGradeIncl31 v A B q y)

#print axioms shrunkTable31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
end
