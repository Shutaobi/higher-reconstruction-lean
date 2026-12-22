import HROriginalKMOriginalArcPivotPolynomialReads
import D5ActualKMUniversalResidualBaseFlat

/-! The old residual dilation with an invertible parameter in an
arbitrary target ring, not merely a K-point. The source is the
literal old EAt chart and its original coefficients, so the target
may be the Laurent polynomial ring of that same chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open W4Universal
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMPivotArcPolynomial
universe u v
variable (K : Type u) [Field K] {A : Type v} [CommRing A]

local instance originalOldResidualPointCartanAlgebra (r : Fin 5) :
    Algebra (OriginalResidualBase K) (EAt K r) := (originalResidualBScalar K r).toAlgebra

def originalOldResidualPointUnitWeight (s : Aˣ) (r : Fin 5) : Bool → Aˣ
  | false => s^3 * (s⁻¹)^r.val
  | true => s^r.val * (s⁻¹)^2

abbrev originalOldResidualPointGround (r : Fin 5) (ρ : EAt K r →+* A) : K →+* A :=
  ρ.comp ((originalResidualBScalar K r).comp MvPolynomial.C)

def originalOldResidualPointCartanDilation (r : Fin 5) (ρ : EAt K r →+* A) (s : Aˣ) :
    OriginalResidualBase K →+* A :=
  MvPolynomial.eval₂Hom (originalOldResidualPointGround K r ρ)
    (fun j => (s : A) * ρ (originalResidualBScalar K r (MvPolynomial.X j)))

def originalOldResidualPointUnitDilation (r : Fin 5) (ρ : EAt K r →+* A) (s : Aˣ) :
    EAt K r →+* A :=
  (MvPolynomial.eval₂Hom (originalOldResidualPointCartanDilation K r ρ s)
    (fun b => (originalOldResidualPointUnitWeight s r b : A) *
      ρ (eAtMk K r (MvPolynomial.X b)))).comp (originalResidualPolynomialEquiv K r).toRingHom

theorem originalOldResidualPointUnitDilation_reads_Cartan (r : Fin 5) (ρ : EAt K r →+* A)
    (s : Aˣ) (b : OriginalResidualBase K) :
    originalOldResidualPointUnitDilation K r ρ s (originalResidualBScalar K r b) =
      originalOldResidualPointCartanDilation K r ρ s b := by
  let e := originalResidualPolynomialEquiv K r
  have he : e (originalResidualBScalar K r b) = MvPolynomial.C b := e.commutes b
  change MvPolynomial.eval₂Hom _ _ (e (originalResidualBScalar K r b)) = _
  rw [he, MvPolynomial.eval₂Hom_C]

theorem originalOldResidualPointUnitDilation_reads_ground (r : Fin 5) (ρ : EAt K r →+* A)
    (s : Aˣ) (a : K) :
    originalOldResidualPointUnitDilation K r ρ s (originalResidualBScalar K r (MvPolynomial.C a)) =
      ρ (originalResidualBScalar K r (MvPolynomial.C a)) := by
  rw [originalOldResidualPointUnitDilation_reads_Cartan, originalOldResidualPointCartanDilation]
  exact MvPolynomial.eval₂Hom_C _ _ _

theorem originalOldResidualPointUnitDilation_reads_root (r j : Fin 5) (ρ : EAt K r →+* A)
    (s : Aˣ) :
    originalOldResidualPointUnitDilation K r ρ s (originalResidualBScalar K r (MvPolynomial.X j)) =
      (s : A) * ρ (originalResidualBScalar K r (MvPolynomial.X j)) := by
  rw [originalOldResidualPointUnitDilation_reads_Cartan, originalOldResidualPointCartanDilation]
  exact MvPolynomial.eval₂Hom_X' _ _ _

theorem originalOldResidualPointUnitDilation_reads_PQ (r : Fin 5) (ρ : EAt K r →+* A)
    (s : Aˣ) (b : Bool) :
    originalOldResidualPointUnitDilation K r ρ s (eAtMk K r (MvPolynomial.X b)) =
      (originalOldResidualPointUnitWeight s r b : A) * ρ (eAtMk K r (MvPolynomial.X b)) := by
  change MvPolynomial.eval₂Hom _ _
    (originalResidualPolynomialEquiv K r (eAtMk K r (MvPolynomial.X b))) = _
  rw [originalResidualPolynomialEquiv_reads_PQ]
  exact MvPolynomial.eval₂Hom_X' _ _ _

#print axioms originalOldResidualPointUnitDilation
#print axioms originalOldResidualPointUnitDilation_reads_Cartan
#print axioms originalOldResidualPointUnitDilation_reads_ground
#print axioms originalOldResidualPointUnitDilation_reads_root
#print axioms originalOldResidualPointUnitDilation_reads_PQ
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
end
