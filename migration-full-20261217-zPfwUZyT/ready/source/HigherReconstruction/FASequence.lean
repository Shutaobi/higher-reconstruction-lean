import HigherReconstruction.NBLocus
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Finite-projective targets inherit extension across a totally acyclic step
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {R M N F G X : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F]
  [AddCommGroup G] [Module R G] [AddCommGroup X] [Module R X]


/-- A two-term slice of a free complete resolution. -/
structure Slice (R N F M : Type u) [CommRing R] [AddCommGroup N] [Module R N]
    [AddCommGroup F] [Module R F] [AddCommGroup M] [Module R M] where
  i : N →ₗ[R] F
  p : F →ₗ[R] M
  inj : Function.Injective i
  onto : Function.Surjective p
  exactness : ∀ x, p x = 0 ↔ ∃ y, i y = x

namespace Slice
variable (e : Slice R N F M)

theorem zero (x : N) : e.p (e.i x) = 0 :=
  (e.exactness _).mpr ⟨x,rfl⟩

def Extends (X : Type u) [AddCommGroup X] [Module R X] : Prop :=
  ∀ v : N →ₗ[R] X, ∃ b : F →ₗ[R] X, ∀ n, b (e.i n) = v n

theorem proj [Module.Projective R X] [Module.Finite R X]
    (h : e.Extends R) : e.Extends X := by
  intro v
  obtain ⟨n,a,b,_,_,hab⟩ := Module.Finite.exists_comp_eq_id_of_projective R X
  choose c hc using fun j : Fin n => h ((LinearMap.proj j).comp (b.comp v))
  refine ⟨a.comp (LinearMap.pi c),fun x => ?_⟩
  have hh : LinearMap.pi c (e.i x) = b (v x) := funext fun j => hc j x
  rw [LinearMap.comp_apply,hh]
  exact LinearMap.congr_fun hab _

theorem descend (f : F →ₗ[R] X) (hz : ∀ n, f (e.i n) = 0) :
    ∃ b : M →ₗ[R] X, ∀ x, b (e.p x) = f x := by
  have hk : LinearMap.ker e.p ≤ LinearMap.ker f := by
    intro x hx
    obtain ⟨y,rfl⟩ := (e.exactness x).mp hx
    exact hz y
  let b := e.p.quotKerEquivOfSurjective e.onto
  refine ⟨((LinearMap.ker e.p).liftQ f hk).comp b.symm.toLinearMap,fun x => ?_⟩
  have hb : b.symm (e.p x) = Submodule.Quotient.mk x :=
    b.symm_apply_eq.mpr rfl
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,hb]
  rfl

theorem factor (f : X →ₗ[R] F) (hz : ∀ x, e.p (f x) = 0) :
    ∃ b : X →ₗ[R] N, ∀ x, e.i (b x) = f x := by
  let a := LinearEquiv.ofInjective e.i e.inj
  let g := f.codRestrict (LinearMap.range e.i) (fun x => (e.exactness _).mp (hz x))
  exact ⟨a.symm.toLinearMap.comp g,fun x =>
    congrArg Subtype.val (a.apply_symm_apply (g x))⟩

#print axioms proj
#print axioms descend
#print axioms factor
end Slice
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

