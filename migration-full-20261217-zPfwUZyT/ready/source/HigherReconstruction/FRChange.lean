import HigherReconstruction.FRPresent
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Base change of the doubled D₅ diagram and its equations
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u
variable {R : Type u} [CommRing R] {S : Type u} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}
  {B : Type u} [Ring B] [Algebra R B] {D : Diagram b B}



open scoped TensorProduct
open Algebra.TensorProduct

variable {C : Type u} [CommRing C] [Algebra R C]
    {b' : Weyl.Vec C} (hb : ∀ i, algebraMap R C (b i) = b' i)

/-- The specialized ordinary diagram, before forming any completion. -/
def specialize (D : Diagram b B) : Diagram b' (C ⊗[R] B) :=
  changeDiagram D (algebraMap R C) (includeRight : B →ₐ[R] C ⊗[R] B).toRingHom
    (fun r => ((includeRight : B →ₐ[R] C ⊗[R] B).commutes r).trans
      (IsScalarTower.algebraMap_apply R C _ r)) hb

theorem specialize_full (h : Full D) : Full (specialize hb D) :=
  full_under D (includeRight : B →ₐ[R] C ⊗[R] B) h

variable {T : Type u} [Ring T] [Algebra C T] [Algebra R T] [IsScalarTower R C T]

def forget (H : Diagram b' T) : Diagram b T where
  E := H.E
  X := H.X
  ortho := H.ortho
  source := H.source
  target := H.target
  first := by
    rw [H.first,Algebra.smul_def,Algebra.smul_def,IsScalarTower.algebraMap_apply R C T,
      map_sub (algebraMap R C),hb,hb]
  second := by
    rw [H.second,Algebra.smul_def,Algebra.smul_def,IsScalarTower.algebraMap_apply R C T,
      map_sub (algebraMap R C),hb,hb]
  fork := by
    rw [H.fork,Algebra.smul_def,Algebra.smul_def,IsScalarTower.algebraMap_apply R C T,
      map_sub (algebraMap R C),hb,hb]
  pos := by
    rw [H.pos,Algebra.smul_def,Algebra.smul_def,IsScalarTower.algebraMap_apply R C T,
      map_neg (algebraMap R C),map_sub (algebraMap R C),hb,hb]
  neg := by
    rw [H.neg,Algebra.smul_def,Algebra.smul_def,IsScalarTower.algebraMap_apply R C T,
      map_neg (algebraMap R C),map_add (algebraMap R C),hb,hb]

def extend (f : B →ₐ[R] T) : C ⊗[R] B →ₐ[C] T :=
  Algebra.TensorProduct.lift (Algebra.ofId C T) f
    (fun r x => Algebra.commutes r (f x))

theorem extend_one (f : B →ₐ[R] T) (x : B) : extend (C:=C) f (1 ⊗ₜ[R] x) = f x := by
  rw [extend,lift_tmul,map_one,one_mul]

#print axioms specialize
#print axioms forget
#print axioms extend_one
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

