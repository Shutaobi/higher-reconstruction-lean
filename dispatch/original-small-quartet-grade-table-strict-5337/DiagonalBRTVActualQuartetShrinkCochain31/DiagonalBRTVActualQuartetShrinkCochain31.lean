import HigherReconstruction.DiagonalBRTVActualQuartetShrinkGrade31

/-! Actual differential on the checked shrunken evaluation image.
Every component commutes with inclusion into the original dg Hom;
d² is proved there and reflected by that same injective inclusion. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
open DiagonalTower (Cochain)
universe u g
variable {k : Type u} [Field k]
variable {O : QuartetShrinkVertex31 → Type u}
variable {Seed : ∀ v, O v → O v → ℤ → Type u}
variable {l : O .word → O .common} {r : O .projective → O .common}
variable (D : ActualQuartetShrinkInputs31.{u,g} k O Seed l r)
variable (v : QuartetShrinkVertex31) (A B : O v)

def imageDifferential31 (n : ℤ) : ↥(D.image31 v A B n) →ₗ[k] ↥(D.image31 v A B (n+1)) where
  toFun x := ⟨((D.tab v).hom A B).d n x.val, D.image31_d x.property⟩
  map_add' x y := Subtype.ext (map_add (((D.tab v).hom A B).d n) x.val y.val)
  map_smul' a x := Subtype.ext (map_smul (((D.tab v).hom A B).d n) a x.val)

def shrunkDifferential31 (n : ℤ) : D.shrunkGrade31 v A B n →ₗ[k] D.shrunkGrade31 v A B (n+1) :=
  (D.shrunkGrade_imageEquiv31 v A B (n+1)).symm.toLinearMap.comp
    ((D.imageDifferential31 v A B n).comp (D.shrunkGrade_imageEquiv31 v A B n).toLinearMap)

theorem shrunkDifferential_read31 (n : ℤ) (x : D.shrunkGrade31 v A B n) :
    D.shrunkGradeIncl31 v A B (n+1) (D.shrunkDifferential31 v A B n x) =
      ((D.tab v).hom A B).d n (D.shrunkGradeIncl31 v A B n x) :=
  congrArg Subtype.val ((D.shrunkGrade_imageEquiv31 v A B (n+1)).apply_symm_apply
    (D.imageDifferential31 v A B n (D.shrunkGrade_imageEquiv31 v A B n x)))

def shrunkCochain31 : Cochain.{u,u} k where
  X n := D.shrunkGrade31 v A B n
  d := D.shrunkDifferential31 v A B
  dd n x := by
    apply D.shrunkGradeIncl_injective31 v A B (n+1+1)
    rw [map_zero, D.shrunkDifferential_read31, D.shrunkDifferential_read31]
    exact ((D.tab v).hom A B).dd n (D.shrunkGradeIncl31 v A B n x)

theorem shrunkCochain_read31 (n : ℤ) (x : (D.shrunkCochain31 v A B).X n) :
    D.shrunkGradeIncl31 v A B (n+1) ((D.shrunkCochain31 v A B).d n x) =
      ((D.tab v).hom A B).d n (D.shrunkGradeIncl31 v A B n x) :=
  D.shrunkDifferential_read31 v A B n x

#print axioms shrunkDifferential_read31
#print axioms shrunkCochain31
#print axioms shrunkCochain_read31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
end
