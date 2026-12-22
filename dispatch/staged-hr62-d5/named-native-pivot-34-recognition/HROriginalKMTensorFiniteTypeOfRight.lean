import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! The ordinary finite-type base-change argument, using the already pinned
tensor-polynomial equivalence and right exactness. This keeps the exact
tensor algebra used by the original second base change; no abstract new
model for the original completed chart is introduced. See the corresponding
instance in mathlib's RingTheory.FiniteStability. -/
noncomputable section
open scoped TensorProduct
namespace HigherReconstruction.D5Contact.HROriginalFiniteType

universe u v w

theorem tensorFiniteTypeOfRight (R : Type u) (L : Type v) (Q : Type w)
    [CommRing R] [CommRing L] [CommRing Q] [Algebra R L] [Algebra R Q]
    (h : Algebra.FiniteType R Q) : Algebra.FiniteType L (L ⊗[R] Q) := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  let g : L ⊗[R] MvPolynomial (Fin n) R →ₐ[L] L ⊗[R] Q :=
    Algebra.TensorProduct.map (AlgHom.id L L) f
  have hsurj : Function.Surjective g := by
    change Function.Surjective (TensorProduct.map (AlgHom.id R L) f)
    exact TensorProduct.map_surjective (fun x => ⟨x, rfl⟩) hf
  let e : MvPolynomial (Fin n) L ≃ₐ[L] L ⊗[R] MvPolynomial (Fin n) R :=
    (MvPolynomial.algebraTensorAlgEquiv R L).symm
  refine Algebra.FiniteType.iff_quotient_mvPolynomial''.mpr ⟨n, g.comp e.toAlgHom, ?_⟩
  exact hsurj.comp e.surjective

#print axioms tensorFiniteTypeOfRight
end HigherReconstruction.D5Contact.HROriginalFiniteType
