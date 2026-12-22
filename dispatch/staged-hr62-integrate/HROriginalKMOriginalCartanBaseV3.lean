import HROriginalKMFirstRefinement
import D5GeoKMUniversalFirstActualVCutEquiv
import D5ActualKMUniversalSixthBaseFlat

/-!
The actual projection of the original first wire scheme is to the
five marked Cartan coordinates, not to a newly chosen affine base.
On each literal raw chart its restriction is the map reading those
same five original b_i. On the normalized v and the Pu charts it is
the same coefficient map used for the actual B-flatness results.
-/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase

open W4Universal HROriginalWireBase HROriginalFirstWire HROriginalFirstRefinement
attribute [local instance] uLeg_open vLeg_open

universe u
variable (K : Type u) [Field K]

abbrev OriginalParameters := MvPolynomial (Fin 5) K

def originalBToSurfaceRaw : OriginalParameters K →+* Raw K :=
  (MvPolynomial.C : Coeff K →+* Raw K).comp
    (MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom

def originalBToWireAmbient : OriginalParameters K →+* FirstUProduct K :=
  (MvPolynomial.C : OldUBase K →+* FirstUProduct K).comp (MvPolynomial.rename OldUParam.root).toRingHom

def originalBToSurface : OriginalParameters K →+* Surface K :=
  (Ideal.Quotient.mk (EquationIdeal K)).comp (originalBToSurfaceRaw K)

def originalBToOldV : OriginalParameters K →+* OldVChart K :=
  (oldVCoeff K).comp (MvPolynomial.rename (some : Fin 5 → Option (Fin 5))).toRingHom

theorem originalSurfaceRaw_reads_Cartan :
    (rawInAmbient K).comp (originalBToSurfaceRaw K) = originalBToWireAmbient K := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change rawInAmbient K (MvPolynomial.C (MvPolynomial.rename (some : Fin 5 → Option (Fin 5))
      (MvPolynomial.C a))) = MvPolynomial.C (MvPolynomial.rename OldUParam.root (MvPolynomial.C a))
    simp only [MvPolynomial.rename_C, rawInAmbient, MvPolynomial.map_C, coeffInAmbient,
      MvPolynomial.eval₂Hom_C]
  · intro j
    change rawInAmbient K (MvPolynomial.C (MvPolynomial.rename (some : Fin 5 → Option (Fin 5))
      (MvPolynomial.X j))) = MvPolynomial.C (MvPolynomial.rename OldUParam.root (MvPolynomial.X j))
    simp only [MvPolynomial.rename_X, rawInAmbient, MvPolynomial.map_C, coeffInAmbient,
      MvPolynomial.eval₂Hom_X']
    rfl

theorem firstUCut_reads_Cartan :
    (uRead K).comp (originalBToSurface K) = (firstUProductCutRead K).comp (originalBToWireAmbient K) := by
  apply RingHom.ext
  intro a
  simp only [uRead, originalBToSurface, RingHom.comp_apply, readSurface, Ideal.Quotient.lift_mk]
  exact congrArg (firstUProductCutRead K) (DFunLike.congr_fun (originalSurfaceRaw_reads_Cartan K) a)

theorem firstVCut_reads_Cartan :
    (vRead K).comp (originalBToSurface K) = (firstVProductCutRead K).comp (originalBToWireAmbient K) := by
  apply RingHom.ext
  intro a
  simp only [vRead, originalBToSurface, RingHom.comp_apply, readSurface, Ideal.Quotient.lift_mk]
  exact congrArg (firstVProductCutRead K) (DFunLike.congr_fun (originalSurfaceRaw_reads_Cartan K) a)

private theorem firstVBase_reads_Cartan :
    (firstVBaseToOldV K).comp (MvPolynomial.rename OldUParam.root).toRingHom = originalBToOldV K := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change firstVBaseToOldV K (MvPolynomial.rename OldUParam.root (MvPolynomial.C a)) =
      oldVCoeff K (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.C a))
    simp only [MvPolynomial.rename_C, firstVBaseToOldV, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  · intro j
    change firstVBaseToOldV K (MvPolynomial.rename OldUParam.root (MvPolynomial.X j)) =
      oldVCoeff K (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) (MvPolynomial.X j))
    simp only [MvPolynomial.rename_X]
    exact firstVBase_read_root K j

theorem firstVNormalized_reads_Cartan :
    (actualFirstVCutEquiv K).toRingHom.comp ((vRead K).comp (originalBToSurface K)) =
      originalBToOldV K := by
  rw [firstVCut_reads_Cartan]
  apply RingHom.ext
  intro a
  change firstVProductCutToChart K
    (firstVProductCutRead K (MvPolynomial.C ((MvPolynomial.rename OldUParam.root).toRingHom a))) =
      originalBToOldV K a
  rw [firstVProductCutToChart_read, firstVRawToOldV_C]
  exact DFunLike.congr_fun (firstVBase_reads_Cartan K) a

variable [CharZero K]

omit [CharZero K] in
theorem firstPuNormalized_reads_Cartan :
    (oldUPrincipalRead K).comp ((actualFirstUCutEquiv K).toRingHom.comp
      ((uRead K).comp (originalBToSurface K))) = oldUPuBScalar K := by
  rw [firstUCut_reads_Cartan]
  apply RingHom.ext
  intro a
  change oldUPrincipalRead K (firstUProductCutToChart K
    (firstUProductCutRead K (MvPolynomial.C ((MvPolynomial.rename OldUParam.root).toRingHom a)))) =
      oldUPuBScalar K a
  rw [firstUProductCutToChart_read, firstURawToChart_C]
  rfl

def firstWireToCartan : firstWire K ⟶ Spec (.of (OriginalParameters K)) :=
  toOriginalHypersurface K ≫ Spec.map (CommRingCat.ofHom (originalBToSurface K))

omit [CharZero K] in
theorem firstWirePu_reads_Cartan :
    puIntoWire K ≫ firstWireToCartan K = Spec.map (CommRingCat.ofHom (oldUPuBScalar K)) := by
  have hRing :
      (CommRingCat.ofHom (originalBToSurface K) ≫ CommRingCat.ofHom (uRead K)) ≫
          ((actualFirstUCutEquiv K).toCommRingCatIso.hom ≫ CommRingCat.ofHom (oldUPrincipalRead K)) =
        CommRingCat.ofHom (oldUPuBScalar K) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact DFunLike.congr_fun (firstPuNormalized_reads_Cartan K) a
  calc
    _ = (puIntoOldU K ≫ (uCutIso K).hom) ≫
        (includeChart (uLeg K) (vLeg K) false ≫ toOriginalHypersurface K) ≫
          Spec.map (CommRingCat.ofHom (originalBToSurface K)) := by
      simp only [puIntoWire, firstWireToCartan, Category.assoc]
    _ = _ := by
      rw [projection_on_u]
      simp only [puIntoOldU, uCutIso, uProjection, ← Spec.map_comp]
      exact congrArg (fun f => Spec.map f) hRing

#print axioms originalSurfaceRaw_reads_Cartan
#print axioms firstUCut_reads_Cartan
#print axioms firstVCut_reads_Cartan
#print axioms firstVNormalized_reads_Cartan
#print axioms firstPuNormalized_reads_Cartan
#print axioms firstWirePu_reads_Cartan

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
