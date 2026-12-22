import HigherReconstruction.HHSemiDual
import HigherReconstruction.HHLinearNormal
import HigherReconstruction.HHOppositeDG
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic

/-!
# Left semi-free approximation, VII: standard t-structure and normal Hom

The sole remaining Hom comparison on the left concerns the actual
normal quotient free bar resolution with transported graded opposite
differential. No crossing from right to left is an input, nor is
finiteness of any Hom between the two given heart objects.
-/
namespace HigherReconstruction.HHSemi
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Preadditive Category
noncomputable section
variable {R C : Type*} [Ring R] [Category C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] {Q : C} (ρ : R →+* (End Q)ᵐᵒᵖ)

open HHBarMap HHArityCone HHArityCone.Opposite
variable {k S T Λ A B : Type*} [Field k] [Algebra k R] [Ring Λ] [Algebra k Λ]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} {N : Model k B R} (L : DGSide N Λ)
  (U : RightAct k R S) (W : RightAct k R T) [FiniteDimensional k T]

def normalOpposite (p : ℤ) :
    NormalH L U W p ≃ₗ[k] NormalH (oppositeSide L) (dualAct W) (dualAct U) p :=
  (barToNormal L U W p).symm.trans ((barOpposite U W N p).trans
    (barToNormal (oppositeSide L) (dualAct W) (dualAct U) p))

theorem normalOpposite_comm (p : ℤ) (x : BarH U W N p) :
    normalOpposite L U W p (barToNormal L U W p x) =
      barToNormal (oppositeSide L) (dualAct W) (dualAct U) p (barOpposite U W N p x) := by
  simp only [normalOpposite, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

variable [HasZeroObject C] [Pretriangulated C]


/-- Only the degree-zero characterizations of the nonpositive and
strictly positive aisles are needed. -/
structure Standard (t : Triangulated.TStructure C) : Prop where
  nonpositive : ∀ X, bounded ρ X 0 → t.le 0 X
  positive : ∀ Y, (∀ i, i ≤ 0 → Subsingleton (H ρ i Y)) → t.ge 1 Y

theorem orthogonal {t : Triangulated.TStructure C} (std : Standard ρ t) : Orthogonal ρ := by
  intro X Y j hx hy
  have lx : t.le 0 (X⟦j⟧) :=
    std.nonpositive _ fun i hi => subsingleton_transfer ρ X i j (hx _ (by omega))
  have gy : t.ge 1 (Y⟦j⟧) :=
    std.positive _ fun i hi => subsingleton_transfer ρ Y i j (hy _ (by omega))
  refine ⟨fun f g => (shiftFunctor C j).map_injective ?_⟩
  exact (t.zero' _ lx gy).trans (t.zero' _ lx gy).symm

variable [Linear k C] [IsTriangulated C] [IsNoetherianRing R]
    [∀ n : ℤ, Functor.Linear k (shiftFunctor C n)]
    [FiniteDimensional k S]
    (D : DualHeart ρ U) (E : DualHeart ρ W)
    (hq : coherent ρ Q) (bq : bounded ρ Q 0)
    {t : Triangulated.TStructure C} (std : Standard ρ t)
include hq bq std

theorem finite_normal (p : ℤ)
    (left : NormalH (oppositeSide L) (dualAct W) (dualAct U) p ≃ₗ[k] (E.obj ⟶ D.obj⟦p⟧)) :
    Module.Finite k (NormalH L U W p) := by
  haveI := finite_dual_hom ρ U W D E hq bq (orthogonal ρ std) p
  exact Module.Finite.equiv ((normalOpposite L U W p).trans left).symm

theorem finite_ext {V : Type*} [AddCommGroup V] [Module k V]
    (p : ℤ) (right : NormalH L U W p ≃ₗ[k] V)
    (left : NormalH (oppositeSide L) (dualAct W) (dualAct U) p ≃ₗ[k] (E.obj ⟶ D.obj⟦p⟧)) :
    Module.Finite k V := by
  haveI := finite_normal ρ L U W D E hq bq std p left
  exact Module.Finite.equiv right

theorem finite_hh (a : Transition M N) (hm : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N a.amap))) (p : ℤ)
    (left : NormalH (oppositeSide L) (dualAct W) (dualAct U) p ≃ₗ[k] (E.obj ⟶ D.obj⟦p⟧)) :
    Module.Finite k (HH M (homActions U W) p) := by
  haveI := finite_normal ρ L U W D E hq bq std p left
  exact Module.Finite.equiv (eq42LinearNormal L U W a hm qi p).symm

end
end HigherReconstruction.HHSemi
