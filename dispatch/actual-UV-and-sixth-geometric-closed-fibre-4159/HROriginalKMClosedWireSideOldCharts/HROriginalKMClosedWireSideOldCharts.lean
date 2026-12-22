import HROriginalKMClosedWireSideCoefficients
import D5GeoKMOriginalFirstUWireOldLeg
import D5GeoKMOriginalFirstVWireOldLeg

/-! The two original first wire affine charts on the actual closed
residue are polynomial lines, with the original reciprocal ratio.
These are not the five residual charts of the second graph. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedWireOrigin
open W4Universal HROriginalFirstVWireSide HROriginalFirstUWireSide HROriginalWireSideRead
open WireSideBaseChange
open Polynomial (C X)
universe u
variable {R A S : Type u} [CommRing R] [CommRing A] [CommRing S]

private theorem sideZeroPolynomial_replace (d : Side R) (f : R →+* S) (h : SideCoefficientsZero d f)
    (q : R →+* A) (e : A ≃+* Chart d) (he : ∀ x, e (q x) = sideBase d x) :
    IsPushout (CommRingCat.ofHom q) (CommRingCat.ofHom f)
      (CommRingCat.ofHom ((sideZeroPolynomial d f h).comp e.toRingHom))
      (CommRingCat.ofHom (C : S →+* Polynomial S)) := by
  refine (sideZeroPolynomial_isPushout d f h).of_iso (Iso.refl _)
    e.symm.toCommRingCatIso (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    change e.symm (sideBase d z) = q z
    exact (RingEquiv.symm_apply_eq _).2 (he z).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.comp_id]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    change sideZeroPolynomial d f h z = sideZeroPolynomial d f h (e (e.symm z))
    exact congrArg (sideZeroPolynomial d f h) (e.apply_symm_apply z).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def closedUOldPolynomialRead : OldUChart K →+* Polynomial K :=
  (sideZeroPolynomial (originalUWireSide K) (originalWireClosedScalar K c i hi)
    (closedUSide_coefficients K c i hi)).comp (originalOldUOneVarEquiv (K := K)).toRingHom

def closedVOldPolynomialRead : OldVChart K →+* Polynomial K :=
  (sideZeroPolynomial (originalVWireSide K) (originalWireClosedScalar K c i hi)
    (closedVSide_coefficients K c i hi)).comp (originalOldVOneVarEquiv (K := K)).toRingHom

theorem closedUOldPolynomial_isPushout :
    IsPushout (CommRingCat.ofHom (originalOldUSurfaceArrow (K := K)))
      (CommRingCat.ofHom (originalWireClosedScalar K c i hi))
      (CommRingCat.ofHom (closedUOldPolynomialRead K c i hi))
      (CommRingCat.ofHom (C : K →+* Polynomial K)) :=
  sideZeroPolynomial_replace _ _ _ _ _ originalOldUOneVarEquiv_surface

theorem closedVOldPolynomial_isPushout :
    IsPushout (CommRingCat.ofHom (originalOldVSurfaceArrow (K := K)))
      (CommRingCat.ofHom (originalWireClosedScalar K c i hi))
      (CommRingCat.ofHom (closedVOldPolynomialRead K c i hi))
      (CommRingCat.ofHom (C : K →+* Polynomial K)) :=
  sideZeroPolynomial_replace _ _ _ _ _ originalOldVOneVarEquiv_surface

theorem closedUOldPolynomial_ratio :
    closedUOldPolynomialRead K c i hi (oldUCoeff K (oldUV K)) = X := by
  have hx : actualFirstUCutEquiv K (originalUSurface_ratio K) = oldUCoeff K (oldUV K) :=
    (firstUProductCutToChart_read K (MvPolynomial.C (oldUV K))).trans
      (firstURawToChart_C K (oldUV K))
  change sideZeroPolynomial (originalUWireSide K) (originalWireClosedScalar K c i hi)
    (closedUSide_coefficients K c i hi)
    (originalUWirePresentation K ((actualFirstUCutEquiv K).symm (oldUCoeff K (oldUV K)))) = _
  rw [← hx, RingEquiv.symm_apply_apply, originalUWirePresentation_ratio, sideZeroPolynomial_X]

theorem closedVOldPolynomial_ratio :
    closedVOldPolynomialRead K c i hi (originalOldVU K) = X := by
  have hx : actualFirstVCutEquiv K (originalVSurface_ratio K) = originalOldVU K :=
    (firstVProductCutToChart_read K (MvPolynomial.C (oldUV K))).trans
      ((firstVRawToOldV_C K (oldUV K)).trans (firstVBase_read_U K))
  change sideZeroPolynomial (originalVWireSide K) (originalWireClosedScalar K c i hi)
    (closedVSide_coefficients K c i hi) (originalOldVOneVarEquiv (K := K) (originalOldVU K)) = _
  rw [← hx, originalOldVOneVarEquiv_cutRatio, sideZeroPolynomial_X]

theorem closedUOldPolynomial_Pu :
    closedUOldPolynomialRead K c i hi (oldUCoeff K (oldUPu K)) = 1 := by
  let d := originalUWireSide K
  let F := sideZeroPolynomial d (originalWireClosedScalar K c i hi) (closedUSide_coefficients K c i hi)
  change F (originalOldUOneVarEquiv (K := K) (oldUCoeff K (oldUPu K))) = 1
  rw [originalOldUOneVarEquiv_Pu]
  have hroot (j : Fin 5) : F (originalWireSideAmbientCoeff K d (oldURoot K j)) = 0 := by
    rw [originalWireSideAmbientCoeff_root]
    change sideZeroPolynomial d (originalWireClosedScalar K c i hi) (closedUSide_coefficients K c i hi)
      (sideBase d (originalWireOriginMark K (.inr (some j)))) = 0
    rw [sideZeroPolynomial_C, originalWireClosedScalar_mark, map_zero]
  have hl (j : Fin 5) : F (originalWireSideAmbientCoeff K d (oldULambda K j)) = 1 := by
    simp only [oldULambda, map_add, map_mul, map_one, hroot, zero_mul, add_zero]
  simp only [oldUPu, map_prod]
  change (∏ j : Fin 5, F (originalWireSideAmbientCoeff K d (oldULambda K j))) = 1
  simp only [hl, Finset.prod_const_one]

#print axioms closedUOldPolynomial_isPushout
#print axioms closedVOldPolynomial_isPushout
#print axioms closedUOldPolynomial_ratio
#print axioms closedVOldPolynomial_ratio
#print axioms closedUOldPolynomial_Pu
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedWireOrigin
