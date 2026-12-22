import HigherReconstruction.PeifferBarRecover

/-! # The intrinsic coefficient bimodule ker ∂ and its canonical coordinates -/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

variable {A M Λ D C : Type u}
  [Ring A] [Ring Λ] [Algebra k A] [Algebra k Λ]
  [AddCommGroup M] [Module k M] [AddCommGroup D] [Module k D]
  [CommRing C] [Module C M] [SMulCommClass C k M]

open PeifferLinear PeifferBridge

open TwoTerm
namespace Kernel
variable {X : Extension k A Λ D} (s : X.Choice)

def left : A →ₗ[k] LinearMap.ker X.bd →ₗ[k] LinearMap.ker X.bd :=
  LinearMap.mk₂ k
    (fun x u => ⟨X.act.L (s.σ x) u.val,by rw [LinearMap.mem_ker,X.left,u.property,mul_zero]⟩)
    (by intro x x' u;apply Subtype.ext; simp [map_add])
    (by intro r x u;apply Subtype.ext; simp [X.smul_L])
    (by intro x u v;apply Subtype.ext; simp [map_add])
    (by intro r x u;apply Subtype.ext; simp [X.L_smul])

def right : LinearMap.ker X.bd →ₗ[k] A →ₗ[k] LinearMap.ker X.bd :=
  LinearMap.mk₂ k
    (fun u x => ⟨X.act.R (s.σ x) u.val,by rw [LinearMap.mem_ker,X.right,u.property,zero_mul]⟩)
    (by intro u v x;apply Subtype.ext; simp [map_add])
    (by intro r u x;apply Subtype.ext; simp [X.R_smul])
    (by intro u x x';apply Subtype.ext; simp [map_add])
    (by intro r u x;apply Subtype.ext; simp [X.smul_R])

def actions : FixedPhi.Actions k k A (LinearMap.ker X.bd) where
  L := left s
  R := right s
  L_one u := by apply Subtype.ext; simp [left,s.unital,X.leftOne]
  R_one u := by apply Subtype.ext; simp [right,s.unital,X.rightOne]
  L_mul x y u := Subtype.ext (X.kernel_associative s x y u.val u.property).1.symm
  R_mul u x y := Subtype.ext (X.kernel_associative s x y u.val u.property).2.symm
  LR x u y := Subtype.ext (X.act.lr (s.σ x) (s.σ y) u.val)
  L_c c x u := map_smul (left s x) c u
  R_c c u x := by rw [map_smul,LinearMap.smul_apply]

def coefficients : Coefficients X s (actions s) where
  e := LinearEquiv.refl k _
  left _ _ _ := rfl
  right _ _ _ := rfl

theorem coefficients_apply (t : X.Choice) (x y z : A) :
    ((coefficients s).cycle t).val x y z =
      ⟨gamma X.act t.σ (fun i j => t.v i j) x y z,(X.representative s t).property.1 x y z⟩ :=
  (coefficients s).cycle_formula t x y z

theorem gamma_zero_iff (t : X.Choice) :
    (actions s).kappa (minimal (coefficients s) t) = 0 ↔ X.cls s t = 0 := by
  rw [signed_kappa (coefficients s) t t,neg_eq_zero,(coefficients s).kappa_zero_iff]

variable (X : Extension k A Λ D) [Nontrivial A]

def chosen : X.Choice := Classical.choice X.choices_exist

theorem nontrivial_target (X : Extension k A Λ D) : Nontrivial Λ := by
  have e := X.onto
  obtain ⟨x,hx⟩ := e 0
  obtain ⟨y,hy⟩ := e 1
  exact ⟨x,y,fun h => zero_ne_one (hx.symm.trans ((congrArg X.q h).trans hy))⟩

def even : Chart k A (LinearMap.ker X.bd) := chart k A _
def original (X : Extension k A Λ D) : Chart k Λ D :=
  letI := nontrivial_target X
  chart k Λ D

def eModel := source (even X) (actions (chosen X)) (minimal (coefficients (chosen X)) (chosen X))
def qModel := target X (original X)
def algebra : DGSide (qModel X) (Total X) := side X (original X)
def strict : Transition (eModel X) (qModel X) :=
  comparison (even X) (original X) (coefficients (chosen X)) (chosen X)

theorem strict_quasi :
    Function.Bijective (Unary.onH ((eModel X).d₁_unary (qModel X) (strict X).amap)) :=
  comparison_quasi (even X) (original X) (coefficients (chosen X)) (chosen X)

theorem minimal_unary : (eModel X).d₁ = 0 := source_d (even X) (minimal (coefficients (chosen X)) (chosen X))

#print axioms coefficients
#print axioms strict_quasi
#print axioms algebra
#print axioms gamma_zero_iff
end Kernel
end HigherReconstruction.PeifferBar

