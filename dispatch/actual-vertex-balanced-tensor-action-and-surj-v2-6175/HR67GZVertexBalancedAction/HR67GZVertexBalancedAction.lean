import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Module.Pi

/-! The actual scalar action of the split labelled vertex algebra.
Balancing uses the endpoint on each side, not the constant k action. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords
open scoped Classical TensorProduct
universe u
variable {k I A B : Type u} [Field k]

/-- Pull vertex coefficients back along a specified endpoint. -/
def endpointPullRing (tag : A → I) : (I → k) →+* (A → k) where
  toFun s a := s (tag a)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def endpointModule (tag : A → I) : Module (I → k) (A → k) :=
  Module.compHom _ (endpointPullRing tag)

theorem endpoint_smul_apply (tag : A → I) (s : I → k) (x : A → k) (a : A) :
    letI := endpointModule (k:=k) tag
    (s • x) a = s (tag a) * x a := rfl

theorem endpoint_smul_single (tag : A → I) (s : I → k) (a : A) (x : k) :
    letI := endpointModule (k:=k) tag
    s • (Pi.single a x : A → k) = Pi.single a (s (tag a) * x) := by
  funext b
  change s (tag b) * (Pi.single a x : A → k) b =
    (Pi.single a (s (tag a) * x) : A → k) b
  by_cases h : b = a
  · subst b
    simp
  · simp [h]

theorem endpointMark_smul_same (tag : A → I) (a : A) (x : k) :
    letI := endpointModule (k:=k) tag
    (Pi.single (tag a) (1 : k) : I → k) • (Pi.single a x : A → k) = Pi.single a x := by
  rw [endpoint_smul_single]
  simp

theorem endpointMark_smul_other (tag : A → I) (i : I) (a : A) (x : k)
    (h : tag a ≠ i) :
    letI := endpointModule (k:=k) tag
    (Pi.single i (1 : k) : I → k) • (Pi.single a x : A → k) = 0 := by
  rw [endpoint_smul_single]
  simp [h]

/-- Distinct middle vertex marks kill the actual balanced pure tensor.
The two scalar actions are the displayed endpoint maps. -/
theorem crossedEndpointSingletonTensor (left : A → I) (right : B → I)
    (a : A) (b : B) (x y : k) (h : left a ≠ right b) :
    letI := endpointModule (k:=k) left
    letI := endpointModule (k:=k) right
    ((Pi.single a x : A → k) ⊗ₜ[I → k] (Pi.single b y : B → k)) = 0 := by
  letI : Module (I → k) (A → k) := endpointModule (k:=k) left
  letI : Module (I → k) (B → k) := endpointModule (k:=k) right
  let e : I → k := Pi.single (left a) 1
  have ha : e • (Pi.single a x : A → k) = Pi.single a x := endpointMark_smul_same left a x
  have hb : e • (Pi.single b y : B → k) = 0 := endpointMark_smul_other right (left a) b y h.symm
  change ((Pi.single a x : A → k) ⊗ₜ[I → k] (Pi.single b y : B → k)) = 0
  calc
    ((Pi.single a x : A → k) ⊗ₜ[I → k] (Pi.single b y : B → k)) =
      (e • (Pi.single a x : A → k)) ⊗ₜ[I → k] (Pi.single b y : B → k) := by rw [ha]
    _ = (Pi.single a x : A → k) ⊗ₜ[I → k] (e • (Pi.single b y : B → k)) := by
      exact TensorProduct.smul_tmul (R:=I → k) e (Pi.single a x : A → k) (Pi.single b y : B → k)
    _ = 0 := by rw [hb, TensorProduct.tmul_zero]

#print axioms endpoint_smul_apply
#print axioms endpointMark_smul_same
#print axioms endpointMark_smul_other
#print axioms crossedEndpointSingletonTensor
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
