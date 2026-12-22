import HROriginalKMSecondOriginalVFrameLandingRing

/-! Native three-arrow Spec factorization of the same exact coefficient
map. Keep the finite categorical shape abstract while rewriting Spec. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameLanding

open W4Universal UniversalResidual HROriginalSecondOriginalVFrameCover HROriginalSecondPivotSpec
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (frame : Fin 4 → Bool)

private theorem spec_map_three {A B C D : CommRingCat.{u}}
    (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) :
    (Spec.map c ≫ Spec.map b) ≫ Spec.map a = Spec.map (a ≫ b ≫ c) := by
  simp only [← Spec.map_comp]

def originalVFrameToOld : originalVFrameScheme K frame ⟶ Spec (.of (OldVChart K)) :=
  Spec.map (CommRingCat.ofHom (originalVFrameFromOld K frame))

theorem originalVFramePatchToPivot_overOld (i : Fin 5) :
    originalVFramePatchToPivot K frame i ≫ pivotToV K i =
      originalVFramePatchIncl K frame i ≫ originalVFrameToOld K frame := by
  let a := CommRingCat.ofHom (oldToResidual K i)
  let b := CommRingCat.ofHom (openSwitchedPivot K i (actualOriginalVChangingSlots frame i))
  let c := (actualOriginalVFramePivotTransition K frame i).toCommRingCatIso.inv
  let a' := CommRingCat.ofHom (originalVFrameFromOld K frame)
  let c' := CommRingCat.ofHom (actualOriginalVFramePivotOpenRead K frame i)
  have h : a ≫ b ≫ c = a' ≫ c' := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact DFunLike.congr_fun (originalVFramePatch_ring_coeff K frame i) x
  calc
    _ = Spec.map (a ≫ b ≫ c) := spec_map_three a b c
    _ = Spec.map (a' ≫ c') := congrArg (fun t => Spec.map t) h
    _ = _ := by
      change Spec.map (a' ≫ c') = Spec.map c' ≫ Spec.map a'
      rw [Spec.map_comp]

#print axioms originalVFramePatchToPivot_overOld

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVFrameLanding
