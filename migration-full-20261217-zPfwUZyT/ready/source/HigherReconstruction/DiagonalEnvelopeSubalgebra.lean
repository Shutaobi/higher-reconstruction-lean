import HigherReconstruction.DiagonalEnvelopeMap

/-!
# The enveloping dg algebra and the genuine algebra map into Bᵉ

The source has the direct sum of tensor cells and its own signed
multiplication. Injectivity of the ambient map checks the laws; it
does not identify the cohomologies.
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open DiagonalRight DiagonalTower DiagonalTensor DiagonalDGA DiagonalWeights
open FormalDiagonalHessian
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {I : Type v} [Fintype I]
variable {b : I → P k I} {p q n : ℤ}

variable {A : DiagonalDGA.Algebra.{u,max u v} k}
    (α : Morphism (RingHom.id k) A (ordinaryAlgebra b))
    (hi : ∀ n, Function.Injective (α.f.app n))

namespace Envelope

include hi in
theorem laws_unit (x : (absolute A).X p) :
    absoluteMul A (zero_add p) (unit A) x = x ∧
    absoluteMul A (add_zero p) x (unit A) = x := by
  constructor
  · apply map_injective α hi p
    rw [map_mul,map_one]
    exact (DiagonalOrdinary.absolute_unit b _).1
  · apply map_injective α hi p
    rw [map_mul,map_one]
    exact (DiagonalOrdinary.absolute_unit b _).2

include hi in
theorem laws_du : (absolute A).d 0 (unit A) = 0 := by
  apply map_injective α hi _
  rw [← (map α).comm,map_one,map_zero]
  exact DiagonalOrdinary.absolute_d_unit b

include hi in
theorem laws_assoc {r t : ℤ} (e : p+q=n) (d : n+r=t)
    (x : (absolute A).X p) (y : (absolute A).X q) (z : (absolute A).X r) :
    absoluteMul A d (absoluteMul A e x y) z =
      absoluteMul A (show p+(q+r)=t by omega) x (absoluteMul A rfl y z) := by
  apply map_injective α hi _
  rw [map_mul,map_mul,map_mul,map_mul]
  exact DiagonalOrdinary.absolute_assoc b e d _ _ _

include hi in
theorem laws_leibniz (e : p+q=n) (x : (absolute A).X p) (y : (absolute A).X q) :
    (absolute A).d n (absoluteMul A e x y) =
    absoluteMul A (show p+1+q=n+1 by omega) ((absolute A).d p x) y +
    twist p (absoluteMul A (show p+(q+1)=n+1 by omega) x ((absolute A).d q y)) := by
  apply map_injective α hi _
  rw [← (map α).comm,map_mul,map_add,twist_map,map_mul,map_mul,
    ← (map α).comm,← (map α).comm]
  exact DiagonalOrdinary.absolute_leibniz b e _ _

end Envelope

def enveloped (hi : ∀ n, Function.Injective (α.f.app n)) : DiagonalDGA.Algebra.{u,max u v} k where
  c := total A.c A.c
  u := Envelope.unit A
  m := Envelope.absoluteMul A
  du := Envelope.laws_du α hi
  unit := Envelope.laws_unit α hi
  assoc := Envelope.laws_assoc α hi
  leibniz := Envelope.laws_leibniz α hi

def envelopeInclusion (hi : ∀ n, Function.Injective (α.f.app n)) :
    Morphism (RingHom.id k) (enveloped α hi) (absoluteAlgebra b) where
  f := {
    app n := {
      toFun := (Envelope.map α).app n
      map_add' := map_add _
      map_smul' c x := map_smul ((Envelope.map α).app n) c x }
    comm := (Envelope.map α).comm }
  one := Envelope.map_one α
  mul := Envelope.map_mul α

theorem enveloped_mul (e : p+q=n) (i : Place p) (j : Place q)
    (x : A.c.X i.p) (y : A.c.X i.q) (z : A.c.X j.p) (w : A.c.X j.q) :
    (enveloped α hi).m e (DiagonalTensor.pure A.c A.c i x y) (DiagonalTensor.pure A.c A.c j z w) =
      twist (i.q*q) (DiagonalTensor.pure A.c A.c (placeProd e i j) (A.m rfl x z) (A.m rfl w y)) :=
  Envelope.absoluteMul_simple A e i j x y z w

theorem envelopeInclusion_pure (i : Place n) (x : A.c.X i.p) (y : A.c.X i.q) :
    (envelopeInclusion α hi).f.app n (DiagonalTensor.pure A.c A.c i x y) =
      simple b i (α.f.app i.p x) (α.f.app i.q y) :=
  Envelope.map_pure α i x y

#print axioms enveloped
#print axioms envelopeInclusion
#print axioms enveloped_mul
#print axioms envelopeInclusion_pure
end
end HigherReconstruction.DiagonalOrdinary
