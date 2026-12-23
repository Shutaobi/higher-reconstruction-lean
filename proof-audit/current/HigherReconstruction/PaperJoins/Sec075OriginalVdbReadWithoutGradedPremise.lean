import HigherReconstruction.PaperJoins.Sec075OriginalMarkedArrow

noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal.OriginalMarkedRead
open HigherReconstruction.CompletedFiltration HigherReconstruction.CompletedQuotient
  HigherReconstruction.CompletedGinzburg HigherReconstruction.PCTensor
open HigherReconstruction.PCDual.Ordinary HigherReconstruction.PCDual.Unbounded
  HigherReconstruction.PCDual.Joint
open scoped Classical

universe u
variable {k I J R Λ : Type u} [Field k] [Fintype I] {q : GradedQuiver I J}
  [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R Λ]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]

/-- Quasi-isomorphy of the original all-vertex arrow, read from the very same
pre-deletion comparison. No independent assumption on images in nonzero degrees. -/
theorem quasi_of_same_original_read75
    (X : HAdjoin.Data k Λ) (e : I) (E : CoefficientDifferential (k:=k) (gamma q))
    {v : I → Λ} (F : OriginalArrow R E v)
    (free : v e = X.e) (total : (∑ i, v i) = 1)
    (U : CoefficientArrow E e (Canonical.start R X))
    (atZero : ∀ y : DegreeZero (gamma q) → k,
      (Canonical.presentation R X).E (F.f y) = U.f (zeroExtend y))
    (weakU : QuasiIso U.chain) :
    QuasiIso ((F.zero X e free total).extend (start_single R X)).chain :=
  original_quasi X e E F free total U atZero
    (fun n hn y hy => (start_single R X).other hn (U.grade n y hy)) weakU

#print axioms quasi_of_same_original_read75
end HigherReconstruction.PCDual.GZ.Literal.OriginalMarkedRead
end
