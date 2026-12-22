import D5ActualKMSpinPlusMixedUOriginalLeg

/-! The actual original U sixth leg on the same wall, into the same
pre-curve mixed ring used by V₂. Exact old and wall scalars are both
checked on the actual original pushout. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open CategoryTheory CategoryTheory.Limits
universe u
variable (K : Type u) [Field K] [CharZero K]

private abbrev actualKMSpinPlusMixedWallUOldLeg : OldUPrincipal K →+* ActualKMSpinPlusMixedWallAmbient K :=
  (actualKMSpinPlusMixedWallRead K).comp (actualKMSpinPlusMixedUOriginalRing K)

private theorem actualKMSpinPlusMixedWallUSquare :
    CommRingCat.ofHom (actualKMSpinPlusWallRead K) ≫
      CommRingCat.ofHom (actualKMSpinPlusMixedWallFromBase K) =
    CommRingCat.ofHom (actualKMSpinPlusWallUActualCartan K) ≫
      CommRingCat.ofHom (actualKMSpinPlusMixedWallUOldLeg K) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact (actualKMSpinPlusMixedWallFromBase_read K a).trans
    (congrArg (actualKMSpinPlusMixedWallRead K) (actualKMSpinPlusMixedUOriginal_reads_Cartan K a)).symm

def actualKMSpinPlusMixedWallFromU : ActualKMSpinPlusWallUAmbientOpen K →+* ActualKMSpinPlusMixedWallAmbient K :=
  ((actualKMSpinPlusWallUOriginalAmbient_isPushout K).desc
    (CommRingCat.ofHom (actualKMSpinPlusMixedWallFromBase K))
    (CommRingCat.ofHom (actualKMSpinPlusMixedWallUOldLeg K))
    (actualKMSpinPlusMixedWallUSquare K)).hom

theorem actualKMSpinPlusMixedWallFromU_reads_base (a : ActualKMSpinPlusWallBase K) :
    actualKMSpinPlusMixedWallFromU K (actualKMSpinPlusWallUAmbientFromBase K a) =
      actualKMSpinPlusMixedWallFromBase K a :=
  RingHom.congr_fun (congrArg (fun v => v.hom) ((actualKMSpinPlusWallUOriginalAmbient_isPushout K).inl_desc
    (CommRingCat.ofHom (actualKMSpinPlusMixedWallFromBase K))
    (CommRingCat.ofHom (actualKMSpinPlusMixedWallUOldLeg K))
    (actualKMSpinPlusMixedWallUSquare K))) a

theorem actualKMSpinPlusMixedWallFromU_reads_old (a : OldUPrincipal K) :
    actualKMSpinPlusMixedWallFromU K (actualKMSpinPlusWallUOriginalToAmbient K a) =
      actualKMSpinPlusMixedWallRead K (actualKMSpinPlusMixedUOriginalRing K a) :=
  RingHom.congr_fun (congrArg (fun v => v.hom) ((actualKMSpinPlusWallUOriginalAmbient_isPushout K).inr_desc
    (CommRingCat.ofHom (actualKMSpinPlusMixedWallFromBase K))
    (CommRingCat.ofHom (actualKMSpinPlusMixedWallUOldLeg K))
    (actualKMSpinPlusMixedWallUSquare K))) a

theorem actualKMSpinPlusMixedWallFromU_reads_oldBase (a : OldUBase K) :
    actualKMSpinPlusMixedWallFromU K (actualKMSpinPlusWallUOriginalToAmbient K (oldUBaseToPu K a)) =
      actualKMSpinPlusMixedWallRead K (exactOldUBaseToVDenseU K a) :=
  (actualKMSpinPlusMixedWallFromU_reads_old K (oldUBaseToPu K a)).trans
    (congrArg (actualKMSpinPlusMixedWallRead K) (actualKMSpinPlusMixedUOriginal_reads_base K a))

#print axioms actualKMSpinPlusMixedWallFromU_reads_base
#print axioms actualKMSpinPlusMixedWallFromU_reads_old
#print axioms actualKMSpinPlusMixedWallFromU_reads_oldBase
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
