import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Finite type is preserved by the exact tensor base change here.
The tensor-polynomial input is already pinned. Use tensor induction
on the actual algebra map; do not unfold it to a large composed linear map. -/
noncomputable section
open scoped TensorProduct
namespace HigherReconstruction.D5Contact.HROriginalFiniteType
universe u v w z

theorem tensorMapId_surj_of_surj (R : Type u) (L : Type v) {P : Type z} {Q : Type w}
    [CommRing R] [CommRing L] [CommRing P] [CommRing Q]
    [Algebra R L] [Algebra R P] [Algebra R Q]
    (f : P →ₐ[R] Q) (hf : Function.Surjective f) :
    Function.Surjective
      (Algebra.TensorProduct.map (AlgHom.id L L) f : L ⊗[R] P →ₐ[L] L ⊗[R] Q) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul l x =>
      obtain ⟨y, hy⟩ := hf x
      refine ⟨l ⊗ₜ[R] y, ?_⟩
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hy]
  | add _ _ sx sy =>
      obtain ⟨a, ha⟩ := sx
      obtain ⟨b, hb⟩ := sy
      exact ⟨a + b, by rw [map_add, ha, hb]⟩

theorem tensorFiniteTypeOfRight (R : Type u) (L : Type v) (Q : Type w)
    [CommRing R] [CommRing L] [CommRing Q] [Algebra R L] [Algebra R Q]
    (h : Algebra.FiniteType R Q) : Algebra.FiniteType L (L ⊗[R] Q) := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  let g : L ⊗[R] MvPolynomial (Fin n) R →ₐ[L] L ⊗[R] Q :=
    Algebra.TensorProduct.map (AlgHom.id L L) f
  have hsurj : Function.Surjective g := tensorMapId_surj_of_surj R L f hf
  let e : MvPolynomial (Fin n) L ≃ₐ[L] L ⊗[R] MvPolynomial (Fin n) R :=
    (MvPolynomial.algebraTensorAlgEquiv R L).symm
  refine Algebra.FiniteType.iff_quotient_mvPolynomial''.mpr ⟨n, g.comp e.toAlgHom, ?_⟩
  exact hsurj.comp e.surjective

#print axioms tensorMapId_surj_of_surj
#print axioms tensorFiniteTypeOfRight
end HigherReconstruction.D5Contact.HROriginalFiniteType
