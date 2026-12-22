import D5ActualKMSpinPlusMixedWallCartanBase
import D5ActualKMSpinPlusWallV2AmbientPushout
import D5ActualKMSpinPlusWallMixedV2AmbientCartan

/-! The actual original V₂ chart leg into the mixed ambient after the
same Cartan wall. Both reads are for its original pushout, before
quotienting by any equation of the curve. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open CategoryTheory CategoryTheory.Limits
open W4Universal UniversalResidual HROriginalKMOriginalCartanBase HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusMixedV2Original_reads_Cartan (a : OriginalParameters K) :
    actualKMSpinPlusWallMixedV2OriginalRing K (actualKMSpinPlusWallV2ActualCartan K a) =
      actualKMSpinPlusMixedAmbientCartan K a := by
  have h : actualKMSpinPlusWallV2ActualCartan K a = originalResidualBScalar K 2 a :=
    RingHom.congr_fun (originalPivotSurfaceScalar_Cartan K 2) a
  rw [h]
  exact actualKMSpinPlusWallMixedV2OriginalRing_coeff K
    (MvPolynomial.rename (some : Fin 5 → Option (Fin 5)) a)

private abbrev actualKMSpinPlusMixedWallV2OldLeg : EAt K 2 →+* ActualKMSpinPlusMixedWallAmbient K :=
  (actualKMSpinPlusMixedWallRead K).comp (actualKMSpinPlusWallMixedV2OriginalRing K)

private theorem actualKMSpinPlusMixedWallV2Square :
    CommRingCat.ofHom (actualKMSpinPlusWallRead K) ≫
      CommRingCat.ofHom (actualKMSpinPlusMixedWallFromBase K) =
    CommRingCat.ofHom (actualKMSpinPlusWallV2ActualCartan K) ≫
      CommRingCat.ofHom (actualKMSpinPlusMixedWallV2OldLeg K) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact (actualKMSpinPlusMixedWallFromBase_read K a).trans
    (congrArg (actualKMSpinPlusMixedWallRead K) (actualKMSpinPlusMixedV2Original_reads_Cartan K a)).symm

def actualKMSpinPlusMixedWallFromV2 : ActualKMSpinPlusWallVPlane K →+* ActualKMSpinPlusMixedWallAmbient K :=
  ((actualKMSpinPlusWallV2Ambient_isPushout K).desc
    (CommRingCat.ofHom (actualKMSpinPlusMixedWallFromBase K))
    (CommRingCat.ofHom (actualKMSpinPlusMixedWallV2OldLeg K))
    (actualKMSpinPlusMixedWallV2Square K)).hom

theorem actualKMSpinPlusMixedWallFromV2_reads_base (a : ActualKMSpinPlusWallBase K) :
    actualKMSpinPlusMixedWallFromV2 K (MvPolynomial.C a) = actualKMSpinPlusMixedWallFromBase K a :=
  RingHom.congr_fun (congrArg (fun v => v.hom) ((actualKMSpinPlusWallV2Ambient_isPushout K).inl_desc
    (CommRingCat.ofHom (actualKMSpinPlusMixedWallFromBase K))
    (CommRingCat.ofHom (actualKMSpinPlusMixedWallV2OldLeg K))
    (actualKMSpinPlusMixedWallV2Square K))) a

theorem actualKMSpinPlusMixedWallFromV2_reads_old (a : EAt K 2) :
    actualKMSpinPlusMixedWallFromV2 K (actualKMSpinPlusWallV2AmbientRead K a) =
      actualKMSpinPlusMixedWallRead K (actualKMSpinPlusWallMixedV2OriginalRing K a) :=
  RingHom.congr_fun (congrArg (fun v => v.hom) ((actualKMSpinPlusWallV2Ambient_isPushout K).inr_desc
    (CommRingCat.ofHom (actualKMSpinPlusMixedWallFromBase K))
    (CommRingCat.ofHom (actualKMSpinPlusMixedWallV2OldLeg K))
    (actualKMSpinPlusMixedWallV2Square K))) a

theorem actualKMSpinPlusMixedWallFromV2_reads_generator :
    actualKMSpinPlusMixedWallFromV2 K ((MvPolynomial.X true : ActualKMSpinPlusWallVPlane K)-1) =
      actualKMSpinPlusMixedWallRead K (actualKMSpinPlusWallMixedV2OriginalRing K (qAt K 2))-1 := by
  rw [map_sub,map_one]
  exact congrArg (fun a : ActualKMSpinPlusMixedWallAmbient K => a-1)
    ((congrArg (actualKMSpinPlusMixedWallFromV2 K) (actualKMSpinPlusWallV2AmbientRead_q K).symm).trans
      (actualKMSpinPlusMixedWallFromV2_reads_old K (qAt K 2)))

#print axioms actualKMSpinPlusMixedV2Original_reads_Cartan
#print axioms actualKMSpinPlusMixedWallFromV2_reads_base
#print axioms actualKMSpinPlusMixedWallFromV2_reads_old
#print axioms actualKMSpinPlusMixedWallFromV2_reads_generator
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
