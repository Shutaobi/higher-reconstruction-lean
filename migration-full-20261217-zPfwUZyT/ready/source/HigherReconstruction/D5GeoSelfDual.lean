import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.FiniteType

/-!
# A finite self-dual module over any commutative ring is reflexive

The chosen abstract self-duality need not be a symmetric pairing. The
evaluation of a dual always splits. Since here the dual is finite and
isomorphic to the triple dual, Orzech makes the retraction injective.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Trace
open Module

variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P] [Module.Finite R P]

theorem reflexive (e : P ≃ₗ[R] Dual R P) : Module.IsReflexive R P := by
  haveI : Module.Finite R (Dual R P) := Module.Finite.equiv e
  let s := Dual.eval R (Dual R P)
  let r := (Dual.eval R P).dualMap
  have split : Function.LeftInverse r s := fun _ => rfl
  let i := e.dualMap.dualMap.symm.trans e.dualMap
  have hi := OrzechProperty.injective_of_surjective_of_injective
    i.toLinearMap r i.injective split.surjective
  haveI : IsReflexive R (Dual R P) :=
    ⟨⟨split.injective,fun z => ⟨r z,hi (split (r z))⟩⟩⟩
  exact Module.equiv e.symm

end Trace

end HigherReconstruction.D5Contact.Formal.Geometry
