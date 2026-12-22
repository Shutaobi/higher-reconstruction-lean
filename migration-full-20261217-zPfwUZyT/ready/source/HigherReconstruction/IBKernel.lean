import HigherReconstruction.IBRepresent

/-!
# The represented kernel is the literal right-module kernel
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Central
open IsLocalRing
open scoped Classical
universe u
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 32000
variable {R : Type u} [CommRing R] {U X Y : Type u}
    [AddCommGroup U] [Module R U] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y]
attribute [local instance] right_action
local notation "D" => (Module.End R U)ᵐᵒᵖ


variable {n m : ℕ}
variable (f : (Fin n → (Module.End R U)ᵐᵒᵖ) →ₗ[(Module.End R U)ᵐᵒᵖ] (Fin m → (Module.End R U)ᵐᵒᵖ))

def post_kernel : (U →ₗ[R] LinearMap.ker (rep (R:=R) (U:=U) (n:=n) (m:=m) f)) →ₗ[D] LinearMap.ker f :=
  ((matrix (R:=R) (U:=U) (ι:=Fin n)).toLinearMap.comp (post (U:=U) (LinearMap.ker (rep (R:=R) (U:=U) (n:=n) (m:=m) f)).subtype)).codRestrict _ fun a =>
    (rep_ker f _).mpr fun x => (a x).property

def represented_kernel : (U →ₗ[R] LinearMap.ker (rep (R:=R) (U:=U) (n:=n) (m:=m) f)) ≃ₗ[D] LinearMap.ker f := by
  apply LinearEquiv.ofBijective (post_kernel f)
  constructor
  · intro a b h
    have e : (LinearMap.ker (rep (R:=R) (U:=U) (n:=n) (m:=m) f)).subtype.comp a =
             (LinearMap.ker (rep (R:=R) (U:=U) (n:=n) (m:=m) f)).subtype.comp b :=
      (matrix (R:=R) (U:=U) (ι:=Fin n)).injective (congrArg Subtype.val h)
    exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun e x)
  · intro v
    let a := (matrix (R:=R) (U:=U) (ι:=Fin n)).symm v.val
    have ha : (matrix (R:=R) (U:=U) (ι:=Fin n)) a = v.val := (matrix (R:=R) (U:=U) (ι:=Fin n)).apply_symm_apply _
    have h : ∀ x, rep (R:=R) (U:=U) (n:=n) (m:=m) f (a x) = 0 := (rep_ker f a).mp (by rw [ha];exact v.property)
    exact ⟨a.codRestrict _ h,Subtype.ext ha⟩

#print axioms post_kernel
#print axioms represented_kernel

end HigherReconstruction.FiniteQuotient.Central

