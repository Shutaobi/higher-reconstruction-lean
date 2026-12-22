import HigherReconstruction.D5GeoCompletedChartQuotient
import HigherReconstruction.D5GeoCompletedChartProduct
import HigherReconstruction.D5GeoCechMarkedSpecialize

/-! Use the *same* right-exact module reduction for the algebra and
its summands. The tensor reduction and the chosen augmentation cannot
differ by an unmarked central algebra automorphism. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open Cech
open scoped TensorProduct
universe u
set_option maxHeartbeats 800000
variable {R S U A Γ : Type u} [CommRing R] [CommRing S] [CommRing U]
    [Algebra R S] [Algebra U S] [Ring A] [Algebra R A] [Ring Γ] [Algebra U Γ]
    (f : Time.FibreMap R S) (hf : algebraMap R S = f.q)
    (ins : Γ →+* A) (e : S ⊗[R] A ≃ₗ[S] S ⊗[U] Γ)

def fromLinear (hf : algebraMap R S = f.q)
    (ho : ∀ x, e ((1:S) ⊗ₜ[R] ins x) = (1:S) ⊗ₜ[U] x) :
    Time.MarkedSpecialization (Γ:=A) (Δ:=S ⊗[U] Γ) f := by
  let q := originalAlgebra e (Algebra.TensorProduct.includeRight.toRingHom.comp ins) ho
  refine { red := q.toRingEquiv.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
           scalars := ?_
           onto := ?_
           kernel := ?_ }
  · intro r
    change q ((1:S) ⊗ₜ[R] (algebraMap R A r)) = _
    rw [show algebraMap R A r = r • (1:A) by rw [Algebra.smul_def,mul_one],
      ← TensorProduct.smul_tmul,Algebra.smul_def,mul_one,hf]
    exact q.commutes _
  · exact e.surjective.comp (Time.ChartTerm.moduleReduction_surj f hf)
  · intro x
    change e ((1:S) ⊗ₜ[R] x) = 0 ↔ _
    rw [map_eq_zero_iff _ e.injective]
    exact Time.ChartTerm.moduleReduction_kernel f hf x

#print axioms fromLinear

theorem fromLinear_apply
    (ho : ∀ x, e ((1:S) ⊗ₜ[R] ins x) = (1:S) ⊗ₜ[U] x) (x : A) :
    (fromLinear f ins e hf ho).red x = e ((1:S) ⊗ₜ[R] x) := rfl

theorem fromLinear_original
    (ho : ∀ x, e ((1:S) ⊗ₜ[R] ins x) = (1:S) ⊗ₜ[U] x) (x : Γ) :
    (fromLinear f ins e hf ho).red (ins x) = (1:S) ⊗ₜ[U] x :=
  (fromLinear_apply f hf ins e ho _).trans (ho x)

#print axioms fromLinear_apply
#print axioms fromLinear_original
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
