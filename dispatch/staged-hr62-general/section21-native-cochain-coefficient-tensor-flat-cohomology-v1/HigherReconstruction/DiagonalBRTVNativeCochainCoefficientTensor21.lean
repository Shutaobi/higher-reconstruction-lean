import HigherReconstruction.DiagonalCohomology
import Mathlib.Algebra.Exact
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Extend the coefficient ring of the actual native cochain, not its
degree-zero category. The incoming boundary and cycle maps use the
original grading and the original DiagonalClasses quotient. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched.NativeCoefficientTensor21
open DiagonalTower (Cochain)
open DiagonalClasses (cycles cls cls_eq exacts)
open scoped TensorProduct
universe u v w
variable {A : Type u} [CommRing A]
variable (B : Type v) [CommRing B] [Algebra A B]

def nativeCoefficientTensor21 (D : Cochain.{u,w} A) : Cochain B where
  X n := B ⊗[A] D.X n
  d n := (D.d n).baseChange B
  dd n x := by
    refine TensorProduct.induction_on x ?_ ?_ ?_
    · rw [map_zero,map_zero]
    · intro b z
      change b ⊗ₜ[A] D.d (n+1) (D.d n z) = 0
      rw [D.dd,TensorProduct.tmul_zero]
    · intro x y hx hy
      rw [map_add,map_add,hx,hy,zero_add]

def nativeCoefficientTensorCycles21 (D : Cochain.{u,w} A) (n : ℤ) :
    B ⊗[A] cycles D n →ₗ[B] cycles (nativeCoefficientTensor21 B D) n := by
  let s := ((cycles D n).subtype).baseChange B
  refine s.codRestrict (cycles (nativeCoefficientTensor21 B D) n) ?_
  intro t
  change (D.d n).baseChange B (s t) = 0
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · rw [map_zero,map_zero]
  · intro b z
    change b ⊗ₜ[A] D.d n z.val = 0
    rw [show D.d n z.val = 0 from z.property,TensorProduct.tmul_zero]
  · intro x y hx hy
    rw [map_add,map_add,hx,hy,zero_add]

theorem nativeCoefficientTensorCycles_tmul_val21 (D : Cochain.{u,w} A) (n : ℤ)
    (b : B) (z : cycles D n) :
    (nativeCoefficientTensorCycles21 B D n (b ⊗ₜ[A] z)).val = b ⊗ₜ[A] z.val := rfl

def nativeCochainIncomingCycle21 (D : Cochain.{u,w} A) (n : ℤ) :
    D.X n →ₗ[A] cycles D (n+1) :=
  (D.d n).codRestrict (cycles D (n+1)) (D.dd n)

theorem nativeCochainIncomingCycle_exact21 (D : Cochain.{u,w} A) (n : ℤ) :
    Function.Exact (nativeCochainIncomingCycle21 D n) (cls D (n+1)) := by
  intro z
  have hzero : cls D (n+1) (0 : cycles D (n+1)) = 0 := map_zero _
  rw [← hzero,cls_eq]
  change z.val - (0 : D.X (n+1)) ∈ boundaries D (n+1) ↔ _
  rw [sub_zero,boundary_at]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,Subtype.ext hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,congrArg Subtype.val hx⟩

theorem nativeCoefficientTensorCycles_incoming21 (D : Cochain.{u,w} A) (n : ℤ)
    (t : B ⊗[A] D.X n) :
    nativeCoefficientTensorCycles21 B D (n+1) ((nativeCochainIncomingCycle21 D n).baseChange B t) =
      nativeCochainIncomingCycle21 (nativeCoefficientTensor21 B D) n t := by
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · simp only [map_zero]
  · intro b x
    apply Subtype.ext
    rfl
  · intro x y hx hy
    simp only [map_add,hx,hy]

#print axioms nativeCoefficientTensor21
#print axioms nativeCoefficientTensorCycles_tmul_val21
#print axioms nativeCochainIncomingCycle_exact21
#print axioms nativeCoefficientTensorCycles_incoming21

end HigherReconstruction.DiagonalEnriched.NativeCoefficientTensor21
end
