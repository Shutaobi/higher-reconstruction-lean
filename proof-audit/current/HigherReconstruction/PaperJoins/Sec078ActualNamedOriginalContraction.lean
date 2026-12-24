import HigherReconstruction.PaperJoins.Sec078OriginalSingleGeometricSideMarkAndEvidence
/-! A named type for the actual geometric quotient, with its original scalar
action, so Lean does not repeatedly synthesize the entire endomorphism
sheaf algebra through every pair of quotient binders. This is definitionally
the literal quotient, not another algebra chosen up to isomorphism. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.D5ActualAffine.OriginalCurveMark.OriginalSameGeometricSide78
open AlgebraicGeometry CategoryTheory FiniteQuotient FiniteQuotient.Standard
open D5ActualAffine D5Contact.Formal.Geometry PeifferBar.Adjoined.Modifying.OneCurve
open ResidueDual.Node.Chart
open scoped ModuleCat.Algebra
variable {k I : Type} [Field k] [Fintype I]
  {R : CommRingCat.{0}} [Algebra k R] [IsLocalRing R] [IsDomain R] [IsNoetherianRing R]
  {X : Scheme.{0}} [CompactSpace X] {f : X ⟶ Spec R}
  {T N : X.Modules} {E : Equation k I R}
  (G : OriginalSameGeometricSide78 E f T N)

def ActualContraction : Type := G.contraction

instance actualContractionRing : Ring G.ActualContraction :=
  letI : G.factor.IsTwoSided := G.factor_two_sided
  Ideal.Quotient.ring G.factor

instance actualContractionAlgebra : Algebra k G.ActualContraction := by
  letI : Algebra k (CategoryTheory.End T) := originalGeometricEndCoefficientAlgebra78 f T
  letI : G.factor.IsTwoSided := G.factor_two_sided
  letI : Semiring G.contraction := (Ideal.Quotient.ring G.factor).toSemiring
  exact inferInstanceAs (Algebra k G.contraction)

def quotientMk (z : CategoryTheory.End T) : G.ActualContraction :=
  letI : G.factor.IsTwoSided := G.factor_two_sided
  Ideal.Quotient.mk G.factor z

def OriginalRead (γ : G.ActualContraction ≃ₐ[k] Stable R ((sections78 f).obj N)) : Prop :=
  ∀ z : CategoryTheory.End T, γ (G.quotientMk z) =
    Ideal.Quotient.mk (freeIdeal R ((sections78 f).obj N))
      (((sections78 f).map G.p₁).hom.comp
        (((sections78 f).map z.asHom).hom.comp ((sections78 f).map G.i₁).hom))

set_option maxHeartbeats 900000 in
theorem actualContractionMark :
    ∃ γ : G.ActualContraction ≃ₐ[k] Stable R ((sections78 f).obj N), G.OriginalRead γ := by
  obtain ⟨γ,read,_⟩ := G.actualMark
  exact ⟨γ,read⟩

#print axioms ActualContraction
#print axioms actualContractionRing
#print axioms actualContractionAlgebra
#print axioms actualContractionMark
end HigherReconstruction.D5ActualAffine.OriginalCurveMark.OriginalSameGeometricSide78
end
