import D5ActualKMSpinPlusMixedWallCartanBase
import D5ActualKMSpinPlusWallUOriginalAmbientPushout
import D5ActualKMSpinPlusWallMixedV2AmbientCartan
import HROriginalKMSixChartSurfaceRingDiagram

/-! The old U→mixed leg is exactly the other leg of the checked native
U/V face. Its coefficient square is obtained by whiskering the actual
over-Wire face with the actual original Cartan scalar. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open CategoryTheory CategoryTheory.Limits
open W4Universal UniversalResidual HROriginalKMOriginalCartanBase HROriginalSecondChartOriginalSurface
open HROriginalKMSixChartSurfaceRingDiagram
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualKMSpinPlusMixedUOriginalRing : OldUPrincipal K →+* OldVDenseU K :=
  (originalSixPairFstRing K none (some (2 : Fin 5))).hom

theorem actualKMSpinPlusMixedUOriginal_reads_base (a : OldUBase K) :
    actualKMSpinPlusMixedUOriginalRing K (oldUBaseToPu K a) = exactOldUBaseToVDenseU K a :=
  exactSixthVToOldVDenseU_base K a

theorem actualKMSpinPlusMixedUOriginal_reads_Cartan (a : OriginalParameters K) :
    actualKMSpinPlusMixedUOriginalRing K (actualKMSpinPlusWallUActualCartan K a) =
      actualKMSpinPlusMixedAmbientCartan K a := by
  have h : actualKMSpinPlusMixedUOriginalRing K (actualKMSpinPlusWallUActualCartan K a) =
      actualKMSpinPlusWallMixedV2OriginalRing K
        (originalPivotSurfaceScalar K 2 (originalBToSurface K a)) :=
    congrArg (fun k : CommRingCat.of (HROriginalWireBase.Surface K) ⟶ CommRingCat.of (OldVDenseU K) =>
      k.hom (originalBToSurface K a)) (originalSixPairRing_same_surface K none (some (2 : Fin 5)))
  have hV : originalPivotSurfaceScalar K 2 (originalBToSurface K a) =
      originalResidualBScalar K 2 a :=
    RingHom.congr_fun (originalPivotSurfaceScalar_Cartan K 2) a
  exact h.trans ((congrArg (actualKMSpinPlusWallMixedV2OriginalRing K) hV).trans
    (actualKMSpinPlusWallMixedV2OriginalRing_coeff K (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) a)))

#print axioms actualKMSpinPlusMixedUOriginal_reads_base
#print axioms actualKMSpinPlusMixedUOriginal_reads_Cartan
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
