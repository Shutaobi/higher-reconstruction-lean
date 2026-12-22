import HigherReconstruction.HR67OriginalRawLengthOneBalanced

/-! An exact compatibility test for an externally supplied, indexed
first-layer basis. An invertible change of coordinates would answer a
different question: equality to the prescribed basis requires these
particular Kronecker-delta readings. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedQuotient CompletedGinzburg
open scoped Classical
universe u
variable {k R M J B : Type u} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ maximalIdeal R)]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}
  (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)
  {q : GradedQuiver (Option Unit) J} {E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q)}
  (F : (Raw.forget (Canonical.start R ((C R M).data k))).data.Hom
    (Raw.forget (E.differential.pc none)).data)

theorem originalRawLengthOne_matches_chosen_basis_iff
    (haug : ∀ j, D.pcRead (F.f.f (nativeOriginalLengthOne (k:=k) q j)) = 0)
    (b : Basis B k ↥D.originalArrowLayer) (σ : J ≃ B) :
    (∀ j, originalRawLengthOneRead D F j (haug j) = b (σ j)) ↔
      ∀ j i, b.repr (originalRawLengthOneRead D F j (haug j)) i =
        (Finsupp.single (σ j) (1 : k)) i := by
  constructor
  · intro h j i
    rw [h j, b.repr_self]
  · intro h j
    apply b.repr.injective
    rw [b.repr_self]
    exact Finsupp.ext (h j)

#print axioms originalRawLengthOne_matches_chosen_basis_iff
end HigherReconstruction.FiniteQuotient.Recognition
end
