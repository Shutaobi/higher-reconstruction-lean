import HigherReconstruction.GVStable
import Mathlib.LinearAlgebra.StdBasis

/-!
# Finite sums of stable isomorphisms
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic
universe u
variable {R M N L P Q : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]
set_option maxHeartbeats 1500000

variable {ι : Type} [Finite ι] {A B C : ι → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
namespace StablePair



def diagonal (a : ∀ i, A i →ₗ[R] B i) :
    (∀ i, A i) →ₗ[R] (∀ i, B i) :=
  LinearMap.pi fun i => (a i).comp (LinearMap.proj i)

theorem diagonal_free (a : ∀ i, Module.End R (A i)) (ha : ∀ i, ViaFree (a i)) :
    ViaFree (diagonal a) := by
  choose P g m free finite b c h using ha
  letI : ∀ i, AddCommGroup (P i) := g
  letI : ∀ i, Module R (P i) := m
  letI : ∀ i, Module.Free R (P i) := free
  letI : ∀ i, Module.Finite R (P i) := finite
  exact ⟨(∀ i, P i),inferInstance,inferInstance,inferInstance,inferInstance,
    diagonal b,diagonal c,fun x => funext fun i => h i (x i)⟩

def sum (x : ∀ i, StablePair R (A i) (B i)) :
    StablePair R (∀ i, A i) (∀ i, B i) where
  a := diagonal fun i => (x i).a
  b := diagonal fun i => (x i).b
  ba := diagonal_free (fun i => (x i).b.comp (x i).a - LinearMap.id) (fun i => (x i).ba)
  ab := diagonal_free (fun i => (x i).a.comp (x i).b - LinearMap.id) (fun i => (x i).ab)

#print axioms diagonal_free
#print axioms sum

end StablePair
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

