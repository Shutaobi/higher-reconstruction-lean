import D5ActualOriginalTargetQuadraticCartanScalar
import D5ActualLocalizationFlatBasic
import Mathlib.Algebra.MvPolynomial.Equiv

/-! The exact two coefficient variables Ẑ,Ŷ of the real original
target are successively polynomial over the marked Cartan ring.
Here we check scalar flatness of that coefficient algebra, not
yet of the monic quotient or of an unrelated target. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u
variable (R : Type u) [CommRing R]

theorem actualUnivariatePolynomial_flat : Module.Flat R (Polynomial R) := by
  letI : Module.Flat R (MvPolynomial PUnit.{1} R) :=
    show Module.Flat R ((PUnit.{1} →₀ ℕ) →₀ R) from inferInstance
  let e : MvPolynomial PUnit.{1} R ≃ₐ[R] Polynomial R := MvPolynomial.pUnitAlgEquiv R
  exact Module.Flat.of_linearEquiv e.symm.toLinearEquiv
end HigherReconstruction.D5ActualAffine

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
open HROriginalKMOriginalCartanBase HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K]

def originalTargetCoeffZPolyAlgEquiv :
    letI : Algebra (OriginalParameters K) (Coeff K) := (originalTargetCoeffRoots K).toAlgebra
    Coeff K ≃ₐ[OriginalParameters K] Polynomial (OriginalParameters K) := by
  letI : Algebra (OriginalParameters K) (Coeff K) := (originalTargetCoeffRoots K).toAlgebra
  exact { originalTargetCoeffPolynomial K with
    commutes' := fun a => RingHom.congr_fun (originalTargetCoeffPolynomial_on_roots K) a }

theorem originalTargetCoeffZ_flat :
    letI : Algebra (OriginalParameters K) (Coeff K) := (originalTargetCoeffRoots K).toAlgebra
    Module.Flat (OriginalParameters K) (Coeff K) := by
  letI : Algebra (OriginalParameters K) (Coeff K) := (originalTargetCoeffRoots K).toAlgebra
  letI : Module.Flat (OriginalParameters K) (Polynomial (OriginalParameters K)) :=
    actualUnivariatePolynomial_flat (OriginalParameters K)
  exact Module.Flat.of_linearEquiv (originalTargetCoeffZPolyAlgEquiv K).toLinearEquiv

def originalTargetCartanToCoeffPoly : OriginalParameters K →+* Polynomial (Coeff K) :=
  (Polynomial.C : Coeff K →+* Polynomial (Coeff K)).comp (originalTargetCoeffRoots K)

theorem originalTargetCoeffZY_flat :
    letI : Algebra (OriginalParameters K) (Polynomial (Coeff K)) := (originalTargetCartanToCoeffPoly K).toAlgebra
    Module.Flat (OriginalParameters K) (Polynomial (Coeff K)) := by
  letI : Algebra (OriginalParameters K) (Coeff K) := (originalTargetCoeffRoots K).toAlgebra
  let cartanAlg : Algebra (OriginalParameters K) (Polynomial (Coeff K)) := (originalTargetCartanToCoeffPoly K).toAlgebra
  letI : Algebra (OriginalParameters K) (Polynomial (Coeff K)) := cartanAlg
  letI : Module (OriginalParameters K) (Polynomial (Coeff K)) :=
    @Algebra.toModule (OriginalParameters K) (Polynomial (Coeff K)) _ _ cartanAlg
  letI : IsScalarTower (OriginalParameters K) (Coeff K) (Polynomial (Coeff K)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Module.Flat (OriginalParameters K) (Coeff K) := originalTargetCoeffZ_flat K
  letI : Module.Flat (Coeff K) (Polynomial (Coeff K)) := actualUnivariatePolynomial_flat (Coeff K)
  exact actualFlat_through_algebra (OriginalParameters K) (Coeff K) (Polynomial (Coeff K))

#print axioms HigherReconstruction.D5ActualAffine.actualUnivariatePolynomial_flat
#print axioms originalTargetCoeffZPolyAlgEquiv
#print axioms originalTargetCoeffZ_flat
#print axioms originalTargetCoeffZY_flat
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
end
