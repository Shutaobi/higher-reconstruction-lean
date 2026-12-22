import HigherReconstruction.HHBarCharBiActualNormalizedSlotNaturality
import HigherReconstruction.HHBarCharBiModule

/-! The existing normalized slot coefficient is linear in each of its
literal outside factors and its arbitrary middle value. At the two
original units, it is that very middle value. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open DiagonalDGA DiagonalRight DiagonalTower DiagonalTensor DiagonalOrdinary
  DiagonalWeights FormalDiagonalHessian

universe u v
variable {k : Type u} [Field k] {I : Type v} [Fintype I]
variable {A : DiagonalDGA.Algebra.{u,max u v} k} {b : I → P k I}
variable {α : Morphism (RingHom.id k) A (ordinaryAlgebra b)}
variable {hi : ∀ q, Function.Injective (α.f.app q)}
variable (N : ModuleR (enveloped α hi).source) (p : ℤ)

def actualNormalizedSlotLinear {s t r d q : ℤ} (h : s+t+r=q) (e : t+r=d) :
    A.c.X t →ₗ[k] A.c.X r →ₗ[k] (N.c ()).X (p+s) →ₗ[k] (N.c ()).X (p+q) :=
  koszulSign k (r*(s+t)) •
    ((DiagonalTensor.pure A.c A.c (⟨t,r,e⟩ : Place d)).compr₂
      (N.act (X:=()) (Y:=()) (p+s) d (p+q) (by omega)))

theorem actualNormalizedSlotLinear_apply {s t r d q : ℤ}
    (h : s+t+r=q) (e : t+r=d) (z : (N.c ()).X (p+s))
    (c : A.c.X t) (a : A.c.X r) :
    actualNormalizedSlotLinear N p h e c a z = actualNormalizedSlotValue N p h e z c a := by
  change koszulSign k (r*(s+t)) • (N.act (X:=()) (Y:=()) (p+s) d (p+q) (by omega)
      (actualNormalizedSlotTensor e c a) z) =
    twist (r*(s+t)) (N.act (X:=()) (Y:=()) (p+s) d (p+q) (by omega)
      (actualNormalizedSlotTensor e c a) z)
  exact (twist_as_sign (k:=k) _ _).symm

theorem actualNormalizedSlotValue_unit (s : ℤ) (z : (N.c ()).X (p+s)) :
    actualNormalizedSlotValue N p (show s+0+0=s by omega) (rfl : (0:ℤ)+0=0)
      z A.u A.u = z := by
  have hu : actualNormalizedSlotTensor (rfl : (0:ℤ)+0=0) A.u A.u =
      (enveloped α hi).source.unit () := rfl
  calc
    _ = twist (0:ℤ) (N.act (X:=()) (Y:=()) (p+s) 0 (p+s) (add_zero (p+s))
        ((enveloped α hi).source.unit ()) z) := by
      unfold actualNormalizedSlotValue
      rw [hu,zero_mul]
    _ = twist (0:ℤ) z := congrArg (twist (0:ℤ)) (N.unital () (p+s) z)
    _ = z := if_pos rfl

#print axioms actualNormalizedSlotLinear_apply
#print axioms actualNormalizedSlotValue_unit
end HigherReconstruction.Characteristic.DiagonalBar
