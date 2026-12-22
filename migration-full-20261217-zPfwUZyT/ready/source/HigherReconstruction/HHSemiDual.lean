import HigherReconstruction.HHSemiHom
import HigherReconstruction.HHDualSimple
import HigherReconstruction.HHOppositeExt

/-!
# Left semi-free approximation, VI: back to right Ext

The source of the left calculation is T^∨ and the target is S^∨.
We require actual degree-zero realizations, not a hypothesis that their Ext
is finite. The triangle and its finite-dimensional Hom target are provided
by HHSemiHom; signed reversal is provided by HHOppositeExt. In fact the
argument works for arbitrary finite-dimensional S and T, not only simples.
-/
namespace HigherReconstruction.HHSemi
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Preadditive Category
noncomputable section
variable {R C : Type*} [Ring R] [Category C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] {Q : C} (ρ : R →+* (End Q)ᵐᵒᵖ)

open HHBarMap HHArityCone HHArityCone.Opposite
variable {k S T : Type*} [Field k] [Algebra k R] [Linear k C]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  (U : RightAct k R S) (W : RightAct k R T)

/-- A heart realization of S^∨ as a left module; the last equality
makes the action comparison explicit on every element. -/
structure DualHeart where
  obj : C
  heart : Heart ρ obj
  e : H ρ 0 obj ≃ₗ[k] DualOf k S
  action : ∀ (a : R) (x : H ρ 0 obj) (s : S), e (a • x) s = e x (U.act a s)

namespace DualHeart
variable {ρ U} (D : DualHeart ρ U)

def actionIso :
    letI := dualLeft U
    H ρ 0 D.obj ≃ₗ[R] DualOf k S := by
  letI := dualLeft U
  exact { D.e.toAddEquiv with
    map_smul' := fun a x => LinearMap.ext (fun s => D.action a x s) }

theorem simple [Module Rᵐᵒᵖ S] [IsScalarTower k Rᵐᵒᵖ S]
    [FiniteDimensional k S] [IsSimpleModule Rᵐᵒᵖ S]
    (D : DualHeart ρ (rightAct k R S)) : IsSimpleModule R (H ρ 0 D.obj) := by
  letI := dualLeft (rightAct k R S)
  letI := simple_dual k R S
  exact IsSimpleModule.congr D.actionIso

theorem finite [FiniteDimensional k S] : Module.Finite k (H ρ 0 D.obj) := by
  haveI := finite_dual k S
  exact Module.Finite.equiv D.e.symm

theorem coh [FiniteDimensional k S] : coherent ρ D.obj := by
  intro i
  by_cases h : i = 0
  · subst i
    letI := dualLeft U
    letI := dualLeft_tower U
    haveI := finite_dual k S
    haveI := Module.Finite.of_restrictScalars_finite k R (DualOf k S)
    exact Module.Finite.equiv D.actionIso.symm
  · haveI := D.heart i h
    infer_instance

theorem bound : bounded ρ D.obj 0 := fun i hi => D.heart i (by omega)

end DualHeart

variable [HasZeroObject C] [Pretriangulated C]

variable [IsTriangulated C] [IsNoetherianRing R]
    [∀ n : ℤ, Functor.Linear k (shiftFunctor C n)]
    [FiniteDimensional k S] [FiniteDimensional k T]
    (D : DualHeart ρ U) (E : DualHeart ρ W)
    (hq : coherent ρ Q) (bq : bounded ρ Q 0) (ortho : Orthogonal ρ)
include hq bq ortho

theorem finite_dual_hom (p : ℤ) : Module.Finite k (E.obj ⟶ D.obj⟦p⟧) :=
  finite_left ρ k hq bq ortho E.obj D.obj E.coh E.bound D.heart D.finite p

variable {A B V : Type*} [AddCommGroup V] [Module k V] {M : Model k A R} (N : Model k B R)

theorem finite_right_ext (p : ℤ) (right : BarH U W N p ≃ₗ[k] V)
    (left : BarH (dualAct W) (dualAct U) (model N) p ≃ₗ[k] (E.obj ⟶ D.obj⟦p⟧)) :
    Module.Finite k V := by
  haveI := finite_dual_hom ρ U W D E hq bq ortho p
  exact finite_right_of_left U W N p right left

/-- The finiteness conclusion on the minimal model, using only the
left bar identification. No separate right Ext hypothesis is needed. -/
theorem finite_minimal_hh (t : Transition M N) (hm : M.d₁ = 0)
    (hqiso : Function.Bijective (Unary.onH (M.d₁_unary N t.amap)))
    (p : ℤ) (left : BarH (dualAct W) (dualAct U) (model N) p ≃ₗ[k] (E.obj ⟶ D.obj⟦p⟧)) :
    Module.Finite k (HH M (homActions U W) p) := by
  haveI := finite_dual_hom ρ U W D E hq bq ortho p
  exact eq42_finite U W t hm hqiso p ((barOpposite U W N p).trans left)

end
end HigherReconstruction.HHSemi
