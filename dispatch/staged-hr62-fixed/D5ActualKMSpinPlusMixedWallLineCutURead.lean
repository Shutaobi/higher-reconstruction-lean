import D5ActualKMSpinPlusMixedWallLineCut
import D5ActualKMSpinPlusMixedWallFromU
import D5ActualKMSpinPlusWallULocalizedAxisReadsOriginal

/-! The same actual mixed line cut restricts to the original localized
U axis. Equality on the old leg comes from the reciprocal map;
the full ring equality uses the actual U Cartan pushout. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open CategoryTheory CategoryTheory.Limits HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusMixedWallLineCut_reads_U_old (a : OldUPrincipal K) :
    actualKMSpinPlusMixedWallLineCut K
      (actualKMSpinPlusMixedWallFromU K (actualKMSpinPlusWallUOriginalToAmbient K a)) =
      actualKMSpinPlusWallUOpenToMixed K
        (actualKMSpinPlusWallULocalizedAxis K (actualKMSpinPlusWallUOriginalToAmbient K a)) := by
  rw [actualKMSpinPlusMixedWallFromU_reads_old,actualKMSpinPlusMixedWallLineCut_reads_old]
  have h : actualKMSpinPlusWallMixedOldVRead K (actualKMSpinPlusMixedUOriginalRing K a) =
      actualKMSpinPlusWallOriginalUSixthToMixed K a :=
    actualKMSpinPlusWallMixedOldVRead_sixth K a
  have hu := RingHom.congr_fun (actualKMSpinPlusWallULocalizedAxis_reads_original K) a
  exact h.trans (congrArg (actualKMSpinPlusWallUOpenToMixed K) hu.symm)

theorem actualKMSpinPlusMixedWallLineCut_reads_U :
    (actualKMSpinPlusMixedWallLineCut K).comp (actualKMSpinPlusMixedWallFromU K) =
      (actualKMSpinPlusWallUOpenToMixed K).comp (actualKMSpinPlusWallULocalizedAxis K) := by
  let f := (actualKMSpinPlusMixedWallLineCut K).comp (actualKMSpinPlusMixedWallFromU K)
  let g := (actualKMSpinPlusWallUOpenToMixed K).comp (actualKMSpinPlusWallULocalizedAxis K)
  have h :
      CommRingCat.ofHom f = CommRingCat.ofHom g := by
    apply (actualKMSpinPlusWallUOriginalAmbient_isPushout K).hom_ext
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro b
      obtain ⟨a,rfl⟩ := (show Function.Surjective (actualKMSpinPlusWallRead K) from
        Ideal.Quotient.mk_surjective) b
      have hC : actualKMSpinPlusWallUAmbientFromBase K (actualKMSpinPlusWallRead K a) =
           actualKMSpinPlusWallUOriginalToAmbient K (actualKMSpinPlusWallUActualCartan K a) :=
        congrArg (fun l : CommRingCat.of (OriginalParameters K) ⟶
          CommRingCat.of (ActualKMSpinPlusWallUAmbientOpen K) => l.hom a)
          (actualKMSpinPlusWallUOriginalAmbient_isPushout K).w
      change f (actualKMSpinPlusWallUAmbientFromBase K (actualKMSpinPlusWallRead K a)) =
        g (actualKMSpinPlusWallUAmbientFromBase K (actualKMSpinPlusWallRead K a))
      rw [hC]
      exact actualKMSpinPlusMixedWallLineCut_reads_U_old K (actualKMSpinPlusWallUActualCartan K a)
    · apply CommRingCat.hom_ext
      exact RingHom.ext (actualKMSpinPlusMixedWallLineCut_reads_U_old K)
  exact congrArg (fun l => l.hom) h

#print axioms actualKMSpinPlusMixedWallLineCut_reads_U_old
#print axioms actualKMSpinPlusMixedWallLineCut_reads_U
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
