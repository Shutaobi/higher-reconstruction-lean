import HigherReconstruction.D5GeoJetStage
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-!
# Recognizing a jetwise comparison as the adic completion

The resulting map is an algebra equivalence over the *specified* map;
flatness is transferred along this equivalence, not along an abstract
isomorphism of rings.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Jets
variable {A B : Type*} [CommRing A] [CommRing B]
  {I : Ideal A} {J : Ideal B} {q : A →+* B}


namespace Recognizes
variable [Algebra A B] [IsAdicComplete J B] (h : Recognizes I J (algebraMap A B))

def value (x : AdicCompletion I A) : B := Classical.choose (h.limit x)

theorem value_spec (n : ℕ) (x : AdicCompletion I A) :
    Ideal.Quotient.mk (J^n) (h.value x) = h.view n x := Classical.choose_spec (h.limit x) n

def toAlg : AdicCompletion I A →ₐ[A] B where
  toFun := h.value
  map_zero' := separate (J:=J) fun n => by rw [value_spec,map_zero,map_zero]
  map_one' := separate (J:=J) fun n => by rw [value_spec,map_one,map_one]
  map_add' x y := separate (J:=J) fun n => by rw [value_spec,map_add,map_add,value_spec,value_spec]
  map_mul' x y := separate (J:=J) fun n => by rw [value_spec,map_mul,map_mul,value_spec,value_spec]
  commutes' a := separate (J:=J) fun n => by
    rw [value_spec]
    change h.stageMap n (AdicCompletion.evalₐ I n (algebraMap A (AdicCompletion I A) a)) = _
    rw [AlgHom.commutes]
    exact stage_apply h n a

theorem bijective : Function.Bijective h.toAlg := by
  constructor
  · intro x y e
    change h.value x = h.value y at e
    exact h.view_ext fun n => by rw [← h.value_spec,← h.value_spec,e]
  · intro b
    obtain ⟨x,hx⟩ := h.approximants b
    refine ⟨x,separate (J:=J) ?_⟩
    intro n
    exact (h.value_spec n x).trans (hx n)

def equivalence : AdicCompletion I A ≃ₐ[A] B := AlgEquiv.ofBijective _ h.bijective

theorem equivalence_eval (n : ℕ) (x : AdicCompletion I A) :
    Ideal.Quotient.mk (J^n) (h.equivalence x) = h.view n x := h.value_spec n x

include h in
theorem flat [IsNoetherianRing A] : Module.Flat A B :=
  Module.Flat.of_linearEquiv h.equivalence.symm.toLinearEquiv

end Recognizes

end Jets

end HigherReconstruction.D5Contact.Formal.Geometry
