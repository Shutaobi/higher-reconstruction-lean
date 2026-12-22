import HROriginalKMOriginalArcPivotPolynomialReads
import Mathlib.RingTheory.Ideal.Operations

/-! First remove only the five original Weyl marks, not any geometric
nilpotents. This is a specialization of the exact EAt ring before
imposing the remaining three original wire-coordinate equations. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open W4Universal UniversalResidual HROriginalKMPivotArcPolynomial
universe u
variable (K : Type u) [Field K]

abbrev ClosedVPivotPoly := MvPolynomial Bool K

def closedVRootEval : OriginalResidualBase K →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (fun _ => 0)

local instance (r : Fin 5) : Algebra (OriginalResidualBase K) (EAt K r) :=
  (originalResidualBScalar K r).toAlgebra

def closedVPivotSpecialize (r : Fin 5) : EAt K r →+* ClosedVPivotPoly K :=
  (MvPolynomial.map (closedVRootEval K)).comp
    (originalResidualPolynomialEquiv K r).toRingEquiv.toRingHom

def closedVb (r : Fin 5) (j : Fin 5) : EAt K r :=
  eAtCoeff K r (MvPolynomial.X (some j))

def closedVPivotRestore (r : Fin 5) : ClosedVPivotPoly K →+* EAt K r :=
  MvPolynomial.eval₂Hom ((eAtCoeff K r).comp MvPolynomial.C)
    (fun j => eAtMk K r (MvPolynomial.X j))

theorem closedVPivotSpecialize_ground (r : Fin 5) (a : K) :
    closedVPivotSpecialize K r (eAtCoeff K r (MvPolynomial.C a)) = MvPolynomial.C a := by
  have h := (originalResidualPolynomialEquiv K r).commutes (MvPolynomial.C a)
  change originalResidualPolynomialEquiv K r
    (originalResidualBScalar K r (MvPolynomial.C a)) = MvPolynomial.C (MvPolynomial.C a) at h
  unfold originalResidualBScalar at h
  change originalResidualPolynomialEquiv K r (eAtCoeff K r
    (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.C a))) = _ at h
  rw [MvPolynomial.rename_C] at h
  change MvPolynomial.map (closedVRootEval K)
    (originalResidualPolynomialEquiv K r (eAtCoeff K r (MvPolynomial.C a))) = _
  rw [h, MvPolynomial.map_C]
  exact congrArg MvPolynomial.C (MvPolynomial.eval₂Hom_C _ _ _)

theorem closedVPivotSpecialize_b (r j : Fin 5) :
    closedVPivotSpecialize K r (closedVb K r j) = 0 := by
  have h := (originalResidualPolynomialEquiv K r).commutes (MvPolynomial.X j)
  change originalResidualPolynomialEquiv K r
    (originalResidualBScalar K r (MvPolynomial.X j)) = MvPolynomial.C (MvPolynomial.X j) at h
  unfold originalResidualBScalar at h
  change originalResidualPolynomialEquiv K r (eAtCoeff K r
    (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.X j))) = _ at h
  rw [MvPolynomial.rename_X] at h
  change MvPolynomial.map (closedVRootEval K)
    (originalResidualPolynomialEquiv K r (eAtCoeff K r (MvPolynomial.X (some j)))) = _
  rw [h, MvPolynomial.map_C, show closedVRootEval K (MvPolynomial.X j) = 0 from
    MvPolynomial.eval₂Hom_X' _ _ _, map_zero]

theorem closedVPivotSpecialize_PQ (r : Fin 5) (j : Bool) :
    closedVPivotSpecialize K r (eAtMk K r (MvPolynomial.X j)) = MvPolynomial.X j := by
  change MvPolynomial.map (closedVRootEval K)
    (originalResidualPolynomialEquiv K r (eAtMk K r (MvPolynomial.X j))) = _
  rw [originalResidualPolynomialEquiv_reads_PQ, MvPolynomial.map_X]

theorem closedVPivotSpecialize_v (r : Fin 5) :
    closedVPivotSpecialize K r (eAtCoeff K r (MvPolynomial.X none)) =
      MvPolynomial.X false * MvPolynomial.X true := by
  have h := congrArg (closedVPivotSpecialize K r) (universal_residual_pq K r)
  simp only [map_mul, pAt, qAt, closedVPivotSpecialize_PQ, ell, map_add] at h
  change _ = closedVPivotSpecialize K r (eAtCoeff K r (MvPolynomial.X none)) +
    closedVPivotSpecialize K r (closedVb K r r) at h
  rw [closedVPivotSpecialize_b, add_zero] at h
  exact h.symm

theorem closedVPivotSpecialize_ell (r j : Fin 5) :
    closedVPivotSpecialize K r (eAtCoeff K r (ell K j)) =
      MvPolynomial.X false * MvPolynomial.X true := by
  simp only [ell, map_add, closedVPivotSpecialize_v]
  change _ + closedVPivotSpecialize K r (closedVb K r j) = _
  rw [closedVPivotSpecialize_b, add_zero]

theorem closedVPivotSpecialize_split (r : Fin 5) :
    (closedVPivotSpecialize K r).comp (closedVPivotRestore K r) =
      RingHom.id (ClosedVPivotPoly K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change closedVPivotSpecialize K r (closedVPivotRestore K r (MvPolynomial.C a)) = MvPolynomial.C a
    rw [show closedVPivotRestore K r (MvPolynomial.C a) = eAtCoeff K r (MvPolynomial.C a) from
      MvPolynomial.eval₂Hom_C _ _ _, closedVPivotSpecialize_ground]
  · intro j
    change closedVPivotSpecialize K r (closedVPivotRestore K r (MvPolynomial.X j)) = MvPolynomial.X j
    rw [show closedVPivotRestore K r (MvPolynomial.X j) = eAtMk K r (MvPolynomial.X j) from
      MvPolynomial.eval₂Hom_X' _ _ _, closedVPivotSpecialize_PQ]

theorem closedVPivotSpecialize_surjective (r : Fin 5) :
    Function.Surjective (closedVPivotSpecialize K r) :=
  fun z => ⟨closedVPivotRestore K r z, DFunLike.congr_fun (closedVPivotSpecialize_split K r) z⟩

#print axioms closedVPivotSpecialize_ground
#print axioms closedVPivotSpecialize_b
#print axioms closedVPivotSpecialize_PQ
#print axioms closedVPivotSpecialize_v
#print axioms closedVPivotSpecialize_ell
#print axioms closedVPivotSpecialize_surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
