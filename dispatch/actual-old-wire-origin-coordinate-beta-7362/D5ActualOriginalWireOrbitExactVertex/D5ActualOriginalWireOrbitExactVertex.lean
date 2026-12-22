import D5ActualOriginalWireOrbitZeroFibre
import D5ActualOriginalWireZeroClosedOrigin
import Mathlib.Tactic.FinCases

/-! The common zero endpoint is the previously fixed polynomial
closed-origin point, not just some point of the old b=0 fibre. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase
universe u
variable {K : Type u} [Field K]
variable (i : K) (hi : i ^ 2 = -1)

abbrev originalWireActualClosedVertex (K : Type u) [Field K] : HROriginalWireBase.Surface K →+* K :=
  (originalWireZeroOriginRead K).comp (originalWireZeroCartanQuotient K)

theorem originalWireActualClosedVertex_fixed :
    originalWirePositiveOrbitValue i hi (originalWireActualClosedVertex K) 0 =
      originalWireActualClosedVertex K := by
  let o := originalWireActualClosedVertex K
  let e := actualWireCartanSurfaceEquiv K i hi
  let f := originalWirePointThroughCartan i hi o
  let q : HROriginalWireBase.Raw K →+* HROriginalWireBase.Surface K :=
    Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K)
  let g := o.comp q
  have hx : g (HROriginalWireBase.x K) = 0 :=
    (originalWireZeroOriginRead_raw K _).trans (by
      simp [HROriginalWireBase.x, originalWireZeroRawRead, originalWireZeroPolyAtOrigin])
  have hy : g (HROriginalWireBase.y K) = 0 :=
    (originalWireZeroOriginRead_raw K _).trans (by
      simp [HROriginalWireBase.y, originalWireZeroRawRead, originalWireZeroPolyAtOrigin])
  have hz : g (MvPolynomial.C (HROriginalWireBase.z K)) = 0 :=
    (originalWireZeroOriginRead_raw K _).trans (by
      simp [HROriginalWireBase.z, originalWireZeroRawRead, originalWireZeroCoeffRead,
        originalWireZeroPolyAtOrigin])
  have hr : actualCartanUniversalPointRoots f = fun _ => 0 := by
    funext j
    change o (e.symm (actualCartanUniversalScalar (actualCartanUniversalRoot K j))) = 0
    rw [actualWireCartanSurfaceEquiv_symm_originalB]
    have h := originalWireZeroCartanQuotient_kills K j
    change originalWireZeroOriginRead K
      (originalWireZeroCartanQuotient K (originalWireCartanAtom K j)) = 0
    rw [h, map_zero]
  have hf : actualCartanUniversalPointFibre f = fun _ => 0 := by
    funext j
    change o (e.symm (Ideal.Quotient.mk (ActualCartanUniversalIdeal K) (MvPolynomial.X j))) = 0
    rw [actualWireCartanSurfaceEquiv_symm_mk]
    change g (cartanWireRaw K i (MvPolynomial.X j)) = 0
    fin_cases j
    · change g (cartanWireRaw K i (MvPolynomial.X (0 : Fin 3))) = 0
      rw [cartanWireRaw_X0]
      simp [hx]
    · change g (cartanWireRaw K i (MvPolynomial.X (1 : Fin 3))) = 0
      rw [cartanWireRaw_X1]
      simp [hz]
    · change g (cartanWireRaw K i (MvPolynomial.X (2 : Fin 3))) = 0
      rw [cartanWireRaw_X2]
      simp [hy]
  have hh : actualCartanUniversalOrbitValue f 0 = f :=
    actualCartanUniversalPoint_ext (actualCartanUniversalOrbitValue_read_ground f 0)
      ((actualCartanUniversalOrbitValue_zero_roots f).trans hr.symm)
      ((actualCartanUniversalOrbitValue_zero_fibre f).trans hf.symm)
  apply RingHom.ext
  intro a
  exact (DFunLike.congr_fun hh (e a)).trans (congrArg o (e.symm_apply_apply a))

theorem originalWirePositiveOrbitValue_zero_eq_actualVertex
    (rho : HROriginalWireBase.Surface K →+* K)
    (h : ∀ a : K, rho (originalBToSurface K (MvPolynomial.C a)) = a) :
    originalWirePositiveOrbitValue i hi rho 0 = originalWireActualClosedVertex K := by
  refine (originalWirePositiveOrbitValue_zero_unique_ground i hi rho _ ?_).trans
    (originalWireActualClosedVertex_fixed i hi)
  intro a
  exact (h a).trans (originalWireZeroOriginRead_constant K a).symm

#print axioms originalWireActualClosedVertex_fixed
#print axioms originalWirePositiveOrbitValue_zero_eq_actualVertex
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.HROriginalWireCartan
end
