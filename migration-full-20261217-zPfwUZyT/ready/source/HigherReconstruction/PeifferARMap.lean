import HigherReconstruction.PeifferARDuality
import HigherReconstruction.PeifferBarKernel

/-! # Constructing B ≃ Ω from the named geometric inputs, on both actions -/
noncomputable section
namespace HigherReconstruction.ResidueDual
open scoped TensorProduct
universe u
variable {k R : Type u} [Field k] [Ring R] [Algebra (O k) R]


open Matlis
namespace Chart
variable {A M : Type u} [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Algebra k R] [IsScalarTower k (O k) R]
  (F : Parameter k A R) (C : Chart k R) (b : FixedPhi.Actions k k A M)

namespace Duality
variable {F C b} (d : Duality F C b)

def omega : M ≃ₗ[k] Omega k R :=
  (d.pairing.trans (C.cech.arrowCongr (LinearEquiv.refl k k))).trans Omega.unwrap.symm

theorem evaluate (x : M) (h : C.H) : Omega.unwrap (d.omega x) (C.cech h) = d.pairing x h := by
  change d.pairing x (C.cech.symm (C.cech h)) = _
  rw [C.cech.symm_apply_apply]

theorem left (a : A) (x : M) :
    d.omega (b.left a x) = F.actions.left a (d.omega x) := by
  apply Omega.unwrap.injective
  apply LinearMap.ext
  intro z
  obtain ⟨h,rfl⟩ := C.cech.surjective z
  change Omega.unwrap (d.omega (b.left a x)) (C.cech h) =
    Omega.unwrap (d.omega x) (onPrincipal (k:=k) (LinearMap.mulRight (O k) (F.q a)) (C.cech h))
  rw [← C.cright,d.evaluate,d.evaluate,d.pairing_left]

theorem right (x : M) (a : A) :
    d.omega (b.right x a) = F.actions.right (d.omega x) a := by
  apply Omega.unwrap.injective
  apply LinearMap.ext
  intro z
  obtain ⟨h,rfl⟩ := C.cech.surjective z
  change Omega.unwrap (d.omega (b.right x a)) (C.cech h) =
    Omega.unwrap (d.omega x) (onPrincipal (k:=k) (LinearMap.mulLeft (O k) (F.q a)) (C.cech h))
  rw [← C.cleft,d.evaluate,d.evaluate,d.pairing_right]

/-- Both variables at once: v ↦ a[1] v b pairs with h ↦ b h a. -/
theorem both (a a' : A) (x : M) (h : C.H) :
    Omega.unwrap (d.omega (b.right (b.left a x) a')) (C.cech h) =
      d.pairing x (C.rhs (F.q a) (C.lhs (F.q a') h)) := by
  rw [d.evaluate,d.pairing_right,d.pairing_left]

open PeifferLinear PeifferBridge PeifferBar

variable {Λ U : Type u} [Ring Λ] [Algebra k Λ] [AddCommGroup U] [Module k U]
  {X : Extension k A Λ U} {s : X.Choice}

def coefficients (w : Duality F C (Kernel.actions s)) : Coefficients X s F.actions where
  e := w.omega
  left a x hx := w.left a ⟨x,hx⟩
  right a x hx := w.right ⟨x,hx⟩ a

#print axioms omega
#print axioms both
#print axioms coefficients
end Duality
end Chart
end HigherReconstruction.ResidueDual

