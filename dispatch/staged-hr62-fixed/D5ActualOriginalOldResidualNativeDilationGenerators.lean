import D5ActualOriginalOldResidualNativeDilationRead

/-! Read the two individual, ordered p,q generators of each true
old residual chart, not just their product. These are the weights
used in comparing literal graph ratios across adjacent charts. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open W4Universal
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMPivotArcPolynomial
universe u
variable (K : Type u) [Field K]

local instance originalOldResidualDilationGeneratorCartan (r : Fin 5) :
    Algebra (OriginalResidualBase K) (EAt K r) := (originalResidualBScalar K r).toAlgebra

theorem originalOldResidualNativeDilation_reads_PQ (s : Kˣ) (r : Fin 5) (b : Bool) :
    originalOldResidualNativeDilation K s r (eAtMk K r (MvPolynomial.X b)) =
      originalResidualBScalar K r
        (MvPolynomial.C (originalOldResidualDilationWeight K s r b : K)) *
      eAtMk K r (MvPolynomial.X b) := by
  let e := originalResidualPolynomialEquiv K r
  let w : OriginalResidualBase K := MvPolynomial.C (originalOldResidualDilationWeight K s r b : K)
  have hw : e (originalResidualBScalar K r w) = MvPolynomial.C w := e.commutes w
  have hu : e (eAtMk K r (MvPolynomial.X b)) = MvPolynomial.X b :=
    originalResidualPolynomialEquiv_reads_PQ K r b
  apply e.injective
  change e (originalOldResidualNativeDilation K s r (eAtMk K r (MvPolynomial.X b))) =
    e (originalResidualBScalar K r w * eAtMk K r (MvPolynomial.X b))
  calc
    _ = originalOldResidualPolynomialDilation K s r (e (eAtMk K r (MvPolynomial.X b))) :=
      originalOldResidualNativeDilation_poly K s r _
    _ = MvPolynomial.C w * MvPolynomial.X b := by
      rw [hu]
      exact originalOldResidualPolynomialDilation_X K s r b
    _ = _ := ((e.map_mul _ _).trans (congrArg₂ (· * ·) hw hu)).symm

#print axioms originalOldResidualNativeDilation_reads_PQ
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
end
