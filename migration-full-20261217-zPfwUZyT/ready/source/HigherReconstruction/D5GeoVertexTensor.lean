import HigherReconstruction.D5GeoCechAlg
import HigherReconstruction.PeifferBridge

/-!
# Deleting a vertex commutes with either scalar extension

No flatness of the Cartan arc or of the vertex quotient is needed:
right exactness suffices. The kernel assertion is about literal finite
sums of x e y. There is no assumed completed deletion law here.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry


namespace Delete
open scoped TensorProduct
open BalancedModel Cech
variable {B A Λ : Type*} [CommRing B] [Ring A] [Ring Λ] [Algebra B A] [Algebra B Λ]
  {q : Λ →ₐ[B] A} {e : Λ}
  (D : Type*) [CommRing D] [Algebra B D]

def vertex (B D : Type*) [CommRing B] [CommRing D] [Algebra B D]
    {Λ : Type*} [Ring Λ] [Algebra B Λ] (e : Λ) : D ⊗[B] Λ := 1 ⊗ₜ[B] e

theorem pure (h : QuotientBy q e) (P : D ⊗[B] Λ → Prop)
    (hz : P 0) (hs : ∀ x y, P (x * vertex B D e * y))
    (ha : ∀ x y, P x → P y → P (x+y))
    (a : D) (x : Λ) (hx : q x = 0) : P (a ⊗ₜ[B] x) := by
  apply h.sums (fun w => P (a ⊗ₜ[B] w)) _ _ _ x hx
  · rw [TensorProduct.tmul_zero];exact hz
  · intro u v
    have h' := hs (a ⊗ₜ[B] u) (1 ⊗ₜ[B] v)
    rwa [vertex,Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
      mul_one,mul_one] at h'
  · intro u v hu hv
    rw [TensorProduct.tmul_add]
    exact ha _ _ hu hv

theorem tensor (h : QuotientBy q e) : QuotientBy (base D q) (vertex B D e) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [vertex,Algebra.TensorProduct.tmul_mul_tmul,one_mul,h.idem]
  · rw [vertex,base_tmul,h.kills,TensorProduct.tmul_zero]
  · exact q.toLinearMap.lTensor_surjective D h.onto
  · intro P hz hs ha z hq
    have ht := lTensor_exact D (LinearMap.exact_subtype_ker_map q.toLinearMap) h.onto
    obtain ⟨w,rfl⟩ := (ht z).mp hq
    clear hq
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero];exact hz
    | tmul a u =>
      rw [LinearMap.lTensor_tmul]
      exact pure D h P hz hs ha a u.val u.property
    | add u v hu hv => rw [map_add];exact ha _ _ hu hv

end Delete

end HigherReconstruction.D5Contact.Formal.Geometry
