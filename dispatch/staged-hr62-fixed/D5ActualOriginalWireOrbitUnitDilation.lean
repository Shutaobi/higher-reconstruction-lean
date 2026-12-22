import D5ActualOriginalWireOrbitEndpoints
import D5ActualCartanUniversalUnitDilation

/-! For a nonzero actual ground scalar, the original Wire orbit value
is obtained by a genuine Wire automorphism through the precise
4917 equivalence. No alternative surface presentation is chosen. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase
universe u v
variable {K : Type u} [Field K] {A : Type v} [CommRing A]
variable (i : K) (hi : i ^ 2 = -1)

def originalWireUnitDilation (s : Kˣ) : HROriginalWireBase.Surface K ≃+* HROriginalWireBase.Surface K :=
  (actualWireCartanSurfaceEquiv K i hi).trans
    ((actualCartanUniversalUnitDilation K s).trans (actualWireCartanSurfaceEquiv K i hi).symm)

theorem originalWirePositiveOrbitValue_unit (rho : HROriginalWireBase.Surface K →+* A) (s : Kˣ) :
    originalWirePositiveOrbitValue i hi rho (rho (originalBToSurface K (MvPolynomial.C (s : K)))) =
      rho.comp (originalWireUnitDilation i hi s).toRingHom := by
  let e := actualWireCartanSurfaceEquiv K i hi
  let f := originalWirePointThroughCartan i hi rho
  have hg : actualCartanUniversalPointGround f (s : K) =
      rho (originalBToSurface K (MvPolynomial.C (s : K))) :=
    congrArg rho (actualWireCartanSurfaceEquiv_symm_originalB K i hi (MvPolynomial.C (s : K)))
  have h := actualCartanUniversalOrbitValue_unit K f s
  rw [hg] at h
  apply RingHom.ext
  intro a
  change actualCartanUniversalOrbitValue f (rho (originalBToSurface K (MvPolynomial.C (s : K))))
      (e a) = _
  exact DFunLike.congr_fun h (e a)

#print axioms originalWireUnitDilation
#print axioms originalWirePositiveOrbitValue_unit
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
end
