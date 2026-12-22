import HigherReconstruction.DiagonalBRTVActualQuartetShrinkLiftedIncl31
import HigherReconstruction.DiagonalBRTVStrictConeFunctorShiftQuasi31

/-! Exact all-grade comparison for the actual image inclusion.
Injectivity follows from the actual boundary predecessor syntax.
Surjectivity only asks that the seed list hits the original
classes, and is supplied by the actual chosen grade representatives. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
open DiagonalRight DiagonalTower
open DiagonalClasses (H cycles cls cls_eq exacts onCycles onH onH_cls)
open DiagonalEnriched (boundaries boundary_at)
universe u
variable {k : Type u} [Field k]
variable {O : QuartetShrinkVertex31 → Type u}
variable {Seed : ∀ v, O v → O v → ℤ → Type u}
variable {l : O .word → O .common} {r : O .projective → O .common}
variable (D : ActualQuartetShrinkInputs31.{u,u+1} k O Seed l r)
variable (v : QuartetShrinkVertex31) (A B : O v)
local notation "Xs" => shrunkLiftedSource31 D v A B
local notation "Ys" => shrunkAmbient31 D v A B
local notation "J" => shrunkLiftedIncl31 D v A B

theorem shrunkLiftedIncl_onH_injective31 (n : ℤ) :
    Function.Injective (onH J n) := by
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, n = m+1 := ⟨n-1,by omega⟩
  intro x y he
  obtain ⟨x,rfl⟩ := (exacts Xs (m+1)).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts Xs (m+1)).mkQ_surjective y
  have hb : (J).app (m+1) x.val - (J).app (m+1) y.val ∈ boundaries Ys (m+1) :=
    (cls_eq (onCycles J (m+1) x) (onCycles J (m+1) y)).mp he
  rw [← map_sub] at hb
  have hY : ∃ z : (Ys).X m, (Ys).d m z = (J).app (m+1) (x.val-y.val) :=
    (boundary_at ((J).app (m+1) (x.val-y.val))).mp hb
  have hX := D.shrunkLiftedIncl_boundaryLift31 v A B (x.val-y.val) hY
  exact (cls_eq x y).mpr ((boundary_at (x.val-y.val)).mpr hX)

def ImageHitsCohomology31 : Prop :=
  ∀ (n : ℤ) (z : H Ys n), ∃ x : cycles Ys n, x.val ∈ D.image31 v A B n ∧ cls Ys n x = z

theorem shrunkLiftedIncl_onH_surjective31 (h : D.ImageHitsCohomology31 v A B) (n : ℤ) :
    Function.Surjective (onH J n) := by
  intro z
  obtain ⟨x,hx,he⟩ := h n z
  refine ⟨cls Xs n (D.shrunkLiftedCycleCover31 v A B x hx),?_⟩
  rw [onH_cls, D.shrunkLiftedCycleCover_read31]
  exact he

theorem shrunkLiftedIncl_quasi31 (h : D.ImageHitsCohomology31 v A B) : Quasi J :=
  Table.quasi_of_bij J (fun n => ⟨D.shrunkLiftedIncl_onH_injective31 v A B n,
    D.shrunkLiftedIncl_onH_surjective31 v A B h n⟩)

#print axioms shrunkLiftedIncl_onH_injective31
#print axioms shrunkLiftedIncl_onH_surjective31
#print axioms shrunkLiftedIncl_quasi31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31.ActualQuartetShrinkInputs31
end
