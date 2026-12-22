import HigherReconstruction.DiagonalBRTVActualQuartetShrinkImage31
import Mathlib.Algebra.Module.Shrink
import Mathlib.Logic.Small.Basic

/-! Resize the actual evaluation image, not the whole large Hom.
The actual linear inclusion reads the original expression value.
No "small ambient Hom" assumption, and no choice of another dg model. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
universe u g
variable {k : Type u} [Field k]
variable {O : QuartetShrinkVertex31 → Type u}
variable {Seed : ∀ v, O v → O v → ℤ → Type u}
variable {l : O .word → O .common} {r : O .projective → O .common}
variable (D : ActualQuartetShrinkInputs31.{u,g} k O Seed l r)
variable (v : QuartetShrinkVertex31) (A B : O v) (n : ℤ)

def imageExpr31 (x : QuartetShrinkExpr31 k O Seed l r v A B n) : ↥(D.image31 v A B n) :=
  ⟨D.eval31 x,⟨x,rfl⟩⟩

theorem imageExpr_surj31 : Function.Surjective (D.imageExpr31 v A B n) := by
  intro y
  obtain ⟨x,hx⟩ := y.property
  exact ⟨x,Subtype.ext hx⟩

instance image_small31 : Small.{u} ↥(D.image31 v A B n) :=
  small_of_surjective (D.imageExpr_surj31 v A B n)

abbrev shrunkGrade31 : Type u := Shrink.{u} ↥(D.image31 v A B n)

def shrunkGrade_imageEquiv31 : D.shrunkGrade31 v A B n ≃ₗ[k] ↥(D.image31 v A B n) :=
  Shrink.linearEquiv k _

def shrunkGradeIncl31 : D.shrunkGrade31 v A B n →ₗ[k] D.raw31 v A B n :=
  (D.image31 v A B n).subtype.comp (D.shrunkGrade_imageEquiv31 v A B n).toLinearMap

theorem shrunkGradeIncl_injective31 : Function.Injective (D.shrunkGradeIncl31 v A B n) := by
  intro x y h
  apply (D.shrunkGrade_imageEquiv31 v A B n).injective
  exact Subtype.ext h

theorem shrunkGradeIncl_mem31 (x : D.shrunkGrade31 v A B n) :
    D.shrunkGradeIncl31 v A B n x ∈ D.image31 v A B n :=
  ((D.shrunkGrade_imageEquiv31 v A B n) x).property

def shrinkInside31 {x : D.raw31 v A B n} (hx : x ∈ D.image31 v A B n) : D.shrunkGrade31 v A B n :=
  (D.shrunkGrade_imageEquiv31 v A B n).symm ⟨x,hx⟩

theorem incl_shrinkInside31 {x : D.raw31 v A B n} (hx : x ∈ D.image31 v A B n) :
    D.shrunkGradeIncl31 v A B n (D.shrinkInside31 v A B n hx) = x :=
  congrArg Subtype.val ((D.shrunkGrade_imageEquiv31 v A B n).apply_symm_apply ⟨x,hx⟩)

#print axioms image_small31
#print axioms shrunkGrade_imageEquiv31
#print axioms shrunkGradeIncl_injective31
#print axioms incl_shrinkInside31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
end
