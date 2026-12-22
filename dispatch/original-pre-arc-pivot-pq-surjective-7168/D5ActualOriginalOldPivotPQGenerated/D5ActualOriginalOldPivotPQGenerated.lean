import HROriginalKMOriginalArcPivotPolynomialReads
import HROriginalKMSecondChartOriginalSurfaceRing

/-! Before any scalar arc is chosen the actual V pivot is generated
over the original Cartan by the same p,q. The checked old elimination
inside the pivot readback is used, not an identification from the
later arc fibre. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual HROriginalKMOriginalCartanBase HROriginalSecondChartOriginalSurface
open HROriginalKMPivotArcPolynomial
universe u
variable (K : Type u) [Field K] (r : Fin 5)

def originalOldPivotCoordinate (j : Bool) : EAt K r :=
  eAtMk K r (MvPolynomial.X j)

theorem originalOldPivotCoordinate_generated :
    Function.Surjective (MvPolynomial.eval₂Hom
      ((originalPivotSurfaceScalar K r).comp (originalBToSurface K)) (originalOldPivotCoordinate K r)) := by
  rw [originalPivotSurfaceScalar_Cartan]
  letI : Algebra (OriginalResidualBase K) (EAt K r) := (originalResidualBScalar K r).toAlgebra
  let e := originalResidualPolynomialEquiv K r
  let m : OriginalResidualPolynomial K →+* EAt K r :=
    MvPolynomial.eval₂Hom (originalResidualBScalar K r) (originalOldPivotCoordinate K r)
  have h : e.toRingHom.comp m = RingHom.id (OriginalResidualPolynomial K) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      have hc : m (MvPolynomial.C b) = originalResidualBScalar K r b := MvPolynomial.eval₂Hom_C _ _ _
      change e (m (MvPolynomial.C b)) = MvPolynomial.C b
      rw [hc]
      exact e.commutes b
    · intro j
      have hx : m (MvPolynomial.X j) = originalOldPivotCoordinate K r j := MvPolynomial.eval₂Hom_X' _ _ _
      change e (m (MvPolynomial.X j)) = MvPolynomial.X j
      rw [hx]
      exact originalResidualPolynomialEquiv_reads_PQ K r j
  intro y
  refine ⟨e y, e.injective ?_⟩
  exact DFunLike.congr_fun h (e y)

#print axioms originalOldPivotCoordinate_generated
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
