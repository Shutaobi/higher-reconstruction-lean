import HigherReconstruction.DiagonalBRTVActualQuartetShrinkCochain31
import HigherReconstruction.DiagonalBRTVBoundedQuotientTableHomLift31

/-! The actual small support includes into the unchanged large
complex after the original Hom raise. Original boundaries in the
image have actual preimages in that same image. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
open DiagonalRight DiagonalTower
open DiagonalClasses (cycles onCycles)
universe u
variable {k : Type u} [Field k]
variable {O : QuartetShrinkVertex31 → Type u}
variable {Seed : ∀ v, O v → O v → ℤ → Type u}
variable {l : O .word → O .common} {r : O .projective → O .common}
variable (D : ActualQuartetShrinkInputs31.{u,u+1} k O Seed l r)
variable (v : QuartetShrinkVertex31) (A B : O v)
abbrev shrunkLiftedSource31 : Cochain.{u,u+1} k := liftCochain (D.shrunkCochain31 v A B)
abbrev shrunkAmbient31 : Cochain.{u,u+1} k := (D.tab v).hom A B
local notation "Xs" => shrunkLiftedSource31 D v A B
local notation "Ys" => shrunkAmbient31 D v A B

def shrunkLiftedIncl31 : Chain Xs Ys where
  app n :=
    { toFun := fun x => D.shrunkGradeIncl31 v A B n x.down
      map_add' := fun x y => map_add (D.shrunkGradeIncl31 v A B n) x.down y.down
      map_smul' := fun a x => map_smul (D.shrunkGradeIncl31 v A B n) a x.down }
  comm n x := (D.shrunkCochain_read31 v A B n x.down).symm

theorem shrunkLiftedIncl_eval31 (n : ℤ) (x : (Xs).X n) :
    (D.shrunkLiftedIncl31 v A B).app n x = D.shrunkGradeIncl31 v A B n x.down := rfl

theorem shrunkLiftedIncl_boundaryLift31 {n : ℤ} (x : (Xs).X (n+1))
    (h : ∃ y : (Ys).X n, (Ys).d n y = (D.shrunkLiftedIncl31 v A B).app (n+1) x) :
    ∃ y : (Xs).X n, (Xs).d n y = x := by
  obtain ⟨y,hy,dy⟩ := D.image31_preimage
    (D.shrunkGradeIncl_mem31 v A B (n+1) x.down) h
  refine ⟨ULift.up (D.shrinkInside31 v A B n hy),?_⟩
  apply ULift.ext
  apply D.shrunkGradeIncl_injective31 v A B (n+1)
  change D.shrunkGradeIncl31 v A B (n+1)
      ((D.shrunkCochain31 v A B).d n (D.shrinkInside31 v A B n hy)) =
    D.shrunkGradeIncl31 v A B (n+1) x.down
  rw [D.shrunkCochain_read31, D.incl_shrinkInside31]
  exact dy

def shrunkLiftedCycleCover31 {n : ℤ} (x : cycles Ys n) (h : x.val ∈ D.image31 v A B n) :
    cycles Xs n := by
  refine ⟨ULift.up (D.shrinkInside31 v A B n h),?_⟩
  change (Xs).d n (ULift.up (D.shrinkInside31 v A B n h)) = 0
  apply ULift.ext
  apply D.shrunkGradeIncl_injective31 v A B (n+1)
  change D.shrunkGradeIncl31 v A B (n+1)
    ((D.shrunkCochain31 v A B).d n (D.shrinkInside31 v A B n h)) =
    D.shrunkGradeIncl31 v A B (n+1) 0
  rw [map_zero, D.shrunkCochain_read31, D.incl_shrinkInside31]
  exact x.property

theorem shrunkLiftedCycleCover_read31 {n : ℤ} (x : cycles Ys n) (h : x.val ∈ D.image31 v A B n) :
    onCycles (D.shrunkLiftedIncl31 v A B) n (D.shrunkLiftedCycleCover31 v A B x h) = x :=
  Subtype.ext (D.incl_shrinkInside31 v A B n h)

#print axioms shrunkLiftedIncl31
#print axioms shrunkLiftedIncl_boundaryLift31
#print axioms shrunkLiftedCycleCover31
#print axioms shrunkLiftedCycleCover_read31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
end
