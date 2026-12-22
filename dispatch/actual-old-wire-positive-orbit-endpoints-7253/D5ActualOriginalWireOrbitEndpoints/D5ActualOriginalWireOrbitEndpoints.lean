import D5ActualCartanUniversalOrbitEndpoints
import D5GeoActualCartanWireSurfaceEquiv

/-! The original Wire itself has the indicated positive orbit, by
the strict 4917 equivalence. Both endpoint maps retain the original
ground, Cartan, and fixed Wire-coordinate reads. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase
universe u v
variable {K : Type u} [Field K] {A : Type v} [CommRing A]
variable (i : K) (hi : i ^ 2 = -1)

abbrev originalWirePointThroughCartan (rho : HROriginalWireBase.Surface K →+* A) :
    ActualCartanUniversalRing K →+* A :=
  rho.comp (actualWireCartanSurfaceEquiv K i hi).symm.toRingHom

def originalWirePositiveOrbit (rho : HROriginalWireBase.Surface K →+* A) :
    HROriginalWireBase.Surface K →+* Polynomial A :=
  (actualCartanUniversalPositiveOrbit (originalWirePointThroughCartan i hi rho)).comp
    (actualWireCartanSurfaceEquiv K i hi).toRingHom

def originalWirePositiveOrbitValue (rho : HROriginalWireBase.Surface K →+* A) (s : A) :
    HROriginalWireBase.Surface K →+* A :=
  (Polynomial.evalRingHom s).comp (originalWirePositiveOrbit i hi rho)

theorem originalWirePositiveOrbitValue_one (rho : HROriginalWireBase.Surface K →+* A) :
    originalWirePositiveOrbitValue i hi rho 1 = rho := by
  apply RingHom.ext
  intro a
  let e := actualWireCartanSurfaceEquiv K i hi
  change actualCartanUniversalOrbitValue (originalWirePointThroughCartan i hi rho) 1 (e a) = _
  rw [actualCartanUniversalOrbitValue_one]
  change rho (e.symm (e a)) = rho a
  rw [e.symm_apply_apply]

theorem originalWirePositiveOrbitValue_zero_root (rho : HROriginalWireBase.Surface K →+* A) (j : Index) :
    originalWirePositiveOrbitValue i hi rho 0 (originalBToSurface K (actualCartanUniversalRoot K j)) = 0 := by
  change actualCartanUniversalOrbitValue (originalWirePointThroughCartan i hi rho) 0
    (actualWireCartanSurfaceEquiv K i hi (originalBToSurface K (actualCartanUniversalRoot K j))) = 0
  rw [actualWireCartanSurfaceEquiv_originalB]
  exact congrFun (actualCartanUniversalOrbitValue_zero_roots (originalWirePointThroughCartan i hi rho)) j

theorem originalWirePositiveOrbitValue_zero_fibre (rho : HROriginalWireBase.Surface K →+* A) (j : Fin 3) :
    originalWirePositiveOrbitValue i hi rho 0
      ((actualWireCartanSurfaceEquiv K i hi).symm
        (Ideal.Quotient.mk (ActualCartanUniversalIdeal K) (MvPolynomial.X j))) = 0 := by
  let e := actualWireCartanSurfaceEquiv K i hi
  change actualCartanUniversalOrbitValue (originalWirePointThroughCartan i hi rho) 0
    (e (e.symm (Ideal.Quotient.mk (ActualCartanUniversalIdeal K) (MvPolynomial.X j)))) = 0
  rw [e.apply_symm_apply]
  exact congrFun (actualCartanUniversalOrbitValue_zero_fibre (originalWirePointThroughCartan i hi rho)) j

theorem originalWirePositiveOrbitValue_read_ground (rho : HROriginalWireBase.Surface K →+* A) (s : A) (a : K) :
    originalWirePositiveOrbitValue i hi rho s (originalBToSurface K (MvPolynomial.C a)) =
      rho (originalBToSurface K (MvPolynomial.C a)) := by
  change actualCartanUniversalOrbitValue (originalWirePointThroughCartan i hi rho) s
    (actualWireCartanSurfaceEquiv K i hi (originalBToSurface K (MvPolynomial.C a))) = _
  rw [actualWireCartanSurfaceEquiv_originalB]
  have h := DFunLike.congr_fun
    (actualCartanUniversalOrbitValue_read_ground (originalWirePointThroughCartan i hi rho) s) a
  change actualCartanUniversalOrbitValue (originalWirePointThroughCartan i hi rho) s
      (actualCartanUniversalScalar (MvPolynomial.C a)) =
    rho ((actualWireCartanSurfaceEquiv K i hi).symm (actualCartanUniversalScalar (MvPolynomial.C a))) at h
  rw [actualWireCartanSurfaceEquiv_symm_originalB] at h
  exact h

#print axioms originalWirePositiveOrbitValue_one
#print axioms originalWirePositiveOrbitValue_zero_root
#print axioms originalWirePositiveOrbitValue_zero_fibre
#print axioms originalWirePositiveOrbitValue_read_ground
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
end
