import D5ActualKMSpinPlusMixedWallCartanBase
import D5ActualCentralCutRingPushout

/-! The literal mixed ring quotient is the base change of the actual
old overlap by the chosen original plus-wall scalar ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine CategoryTheory CategoryTheory.Limits
open HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K]

private theorem actualKMSpinPlusMixedWall_isPushout_at_generator
    (z : OldVDenseU K)
    (hz : z = actualKMSpinPlusMixedAmbientCartan K (actualKMSpinPlusWallEquation K))
    (g : ActualKMSpinPlusWallBase K →+* ActualCentralCutRing z)
    (hg : ∀ a : OriginalParameters K, g (actualKMSpinPlusWallRead K a) =
      actualCentralCutMap z (actualKMSpinPlusMixedAmbientCartan K a)) :
    IsPushout (CommRingCat.ofHom (actualKMSpinPlusWallRead K))
      (CommRingCat.ofHom (actualKMSpinPlusMixedAmbientCartan K)) (CommRingCat.ofHom g)
      (CommRingCat.ofHom (actualCentralCutMap z)) := by
  subst z
  let f := actualKMSpinPlusMixedAmbientCartan K
  let t := actualKMSpinPlusWallEquation K
  have hG : g = actualCentralCutScalar f t := by
    apply RingHom.ext
    intro x
    obtain ⟨a,rfl⟩ := (show Function.Surjective (actualKMSpinPlusWallRead K) from
      Ideal.Quotient.mk_surjective) x
    exact (hg a).trans (actualCentralCutScalar_reads f t a).symm
  rw [hG]
  exact actualCentralCut_ring_pushout f t

theorem actualKMSpinPlusMixedWallCartan_isPushout :
    IsPushout (CommRingCat.ofHom (actualKMSpinPlusWallRead K))
      (CommRingCat.ofHom (actualKMSpinPlusMixedAmbientCartan K))
      (CommRingCat.ofHom (actualKMSpinPlusMixedWallFromBase K))
      (CommRingCat.ofHom (actualKMSpinPlusMixedWallRead K)) :=
  actualKMSpinPlusMixedWall_isPushout_at_generator K _
    (actualKMSpinPlusMixedAmbientCartan_wall K).symm
    (actualKMSpinPlusMixedWallFromBase K) (actualKMSpinPlusMixedWallFromBase_read K)

#print axioms actualKMSpinPlusMixedWallCartan_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
