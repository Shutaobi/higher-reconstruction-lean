import D5ActualOriginalWireOrbitEndpoints
import D5ActualOriginalWireZeroCartanPushout

/-! The zero endpoint of the already checked old Wire orbit
factors through the literal b=0 fibre, and the endpoint is the
same for all points with the same original ground reading. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase
universe u v
variable {K : Type u} [Field K] {A : Type v} [CommRing A]
variable (i : K) (hi : i ^ 2 = -1)

def originalWirePositiveOrbitZero_throughLiteralFibre
    (rho : HROriginalWireBase.Surface K →+* A) : OriginalWireZeroCartanRing K →+* A :=
  Ideal.Quotient.lift (originalWireZeroCartanIdeal K)
    (originalWirePositiveOrbitValue i hi rho 0) (by
      have hk : originalWireZeroCartanIdeal K ≤
          RingHom.ker (originalWirePositiveOrbitValue i hi rho 0) := by
        apply Ideal.span_le.mpr
        rintro _ ⟨j, rfl⟩
        exact RingHom.mem_ker.mpr (originalWirePositiveOrbitValue_zero_root i hi rho j)
      intro a ha
      exact RingHom.mem_ker.mp (hk ha))

theorem originalWirePositiveOrbitZero_throughLiteralFibre_reads
    (rho : HROriginalWireBase.Surface K →+* A) :
    (originalWirePositiveOrbitZero_throughLiteralFibre i hi rho).comp
        (originalWireZeroCartanQuotient K) =
      originalWirePositiveOrbitValue i hi rho 0 := by
  apply RingHom.ext
  intro a
  rfl

theorem originalWirePositiveOrbitValue_zero_unique_ground
    (rho sigma : HROriginalWireBase.Surface K →+* A)
    (h : ∀ a : K, rho (originalBToSurface K (MvPolynomial.C a)) =
      sigma (originalBToSurface K (MvPolynomial.C a))) :
    originalWirePositiveOrbitValue i hi rho 0 = originalWirePositiveOrbitValue i hi sigma 0 := by
  let e := actualWireCartanSurfaceEquiv K i hi
  let f := originalWirePointThroughCartan i hi rho
  let g := originalWirePointThroughCartan i hi sigma
  have hground : actualCartanUniversalPointGround f = actualCartanUniversalPointGround g := by
    apply RingHom.ext
    intro a
    change rho (e.symm (actualCartanUniversalScalar (MvPolynomial.C a))) =
      sigma (e.symm (actualCartanUniversalScalar (MvPolynomial.C a)))
    rw [actualWireCartanSurfaceEquiv_symm_originalB]
    exact h a
  have hzero := actualCartanUniversalOrbitValue_zero_unique f g hground
  apply RingHom.ext
  intro a
  exact DFunLike.congr_fun hzero (e a)

#print axioms originalWirePositiveOrbitZero_throughLiteralFibre
#print axioms originalWirePositiveOrbitZero_throughLiteralFibre_reads
#print axioms originalWirePositiveOrbitValue_zero_unique_ground
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
end
