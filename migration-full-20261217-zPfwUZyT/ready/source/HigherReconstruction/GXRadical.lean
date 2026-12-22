import Mathlib.RingTheory.Jacobson.Ideal
import HigherReconstruction.GXUnits
import HigherReconstruction.GXSource

/-!
# Jacobson radical of a complete local Jacobi algebra without finiteness of the quotient
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

variable {A : Type u} [Ring A] [Algebra k A]

theorem radical_of_character (χ : A →ₐ[k] k)
    (hu : ∀ x : A, IsUnit x ↔ χ x ≠ 0) (x : A) :
    x ∈ Ring.jacobson A ↔ χ x = 0 := by
  rw [←Ideal.jacobson_bot,Ideal.mem_jacobson_iff]
  constructor
  · intro h
    by_contra hn
    obtain ⟨u,rfl⟩ := (hu x).mpr hn
    obtain ⟨z,hz⟩ := h (-↑u⁻¹)
    rw [Ideal.mem_bot,mul_assoc,neg_mul,Units.inv_mul, mul_neg, mul_one,
      neg_add_cancel, zero_sub] at hz
    have hv := congrArg χ hz
    rw [map_neg,map_one,map_zero,neg_eq_zero] at hv
    exact one_ne_zero hv
  · intro hx y
    have hy : IsUnit (y*x+1) := (hu _).mpr (by
      rw [map_add,map_mul,map_one,hx,mul_zero,zero_add];exact one_ne_zero)
    obtain ⟨u,he⟩ := hy
    refine ⟨↑u⁻¹,?_⟩
    rw [Ideal.mem_bot,mul_assoc,←mul_add_one,←he,Units.inv_mul,sub_self]

theorem free_radical [Fintype J] (x : Free k J) :
    x ∈ Ring.jacobson (Free k J) ↔ Van 1 x := by
  rw [Van.one]
  exact radical_of_character (augFree k J) (fun _ => ⟨fun hx => (hx.map (augFree k J)).ne_zero,free_unit⟩) x

variable {W : Series k J} (h : Normal (bouquet J) W)

theorem jac_radical [Fintype J] (x : JacRing W) :
    x ∈ Ring.jacobson (JacRing W) ↔ aug h x = 0 :=
  radical_of_character (aug h) (jac_unit h) x

include h in
theorem image_radical [Fintype J] (x : JacRing W) :
    x ∈ Ring.jacobson (JacRing W) ↔ ∃ y : Free k J, Van 1 y ∧ πFree W y = x := by
  rw [jac_radical h]
  constructor
  · obtain ⟨y,rfl⟩ := πFree_surjective W x
    intro hy
    exact ⟨y,Van.one.mpr hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact Van.one.mp hy

#print axioms free_radical
#print axioms jac_radical
#print axioms image_radical
end HigherReconstruction.PCDual.GZ.Jacobi
