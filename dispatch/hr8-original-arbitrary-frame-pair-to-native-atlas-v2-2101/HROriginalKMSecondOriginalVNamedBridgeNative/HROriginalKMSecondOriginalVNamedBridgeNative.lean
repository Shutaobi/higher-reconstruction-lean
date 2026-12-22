import HROriginalKMSecondOriginalVNamedBridge
import HROriginalKMSecondOriginalVFrameCover

/-!
Scheme reading of the exact accepted larger/smaller old-v ring
comparison.  Keep the instance-sensitive three-arrow Spec chain
over abstract rings rather than globally simplifying a named frame.
-/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVNamedBridgeNative

open W4Universal UniversalResidual HROriginalSecondPivotUnion
open HROriginalSecondOriginalVFrameCover HROriginalSecondOriginalVFrameUnion
open HROriginalSecondOriginalVNamedBridge
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (frame : Fin 4 → Bool)

private theorem spec_three_right {A B C D : CommRingCat.{u}}
    (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) :
    Spec.map c ≫ Spec.map b ≫ Spec.map a = Spec.map ((a ≫ b) ≫ c) := by
  simp only [← Spec.map_comp]

theorem fromNamedPivotToLargerFrame_reads_scheme (r : Fin 5) (B J : Finset (Fin 4))
    (hL : actualOriginalVChangingSlots frame r ⊆ J) (hB : B ⊆ J) :
    Spec.map (CommRingCat.ofHom (fromNamedPivotToLargerFrame K frame r B J hL hB)) ≫ pivotOpen K r B =
      originalFrameSlotMap K frame (actualOriginalVChangingSlots frame r) J hL ≫ originalVFramePatchToPivot K frame r := by
  let L := actualOriginalVChangingSlots frame r
  let a := CommRingCat.ofHom (openSwitchedPivot K r L)
  let b := (actualOriginalVFramePivotTransition K frame r).toCommRingCatIso.inv
  let c := CommRingCat.ofHom (originalFrameSlotRestrict K frame L J hL)
  let a' := CommRingCat.ofHom (openSwitchedPivot K r B)
  let c' := CommRingCat.ofHom (fromNamedPivotToLargerFrame K frame r B J hL hB)
  have hRing : a' ≫ c' = (a ≫ b) ≫ c := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    exact DFunLike.congr_fun (fromNamedPivotToLargerFrame_reads_small K frame r B J hL hB) z
  calc
    _ = Spec.map (a' ≫ c') := by
      change Spec.map c' ≫ Spec.map a' = Spec.map (a' ≫ c')
      rw [Spec.map_comp]
    _ = Spec.map ((a ≫ b) ≫ c) := congrArg (fun t => Spec.map t) hRing
    _ = _ := (spec_three_right a b c).symm

#print axioms fromNamedPivotToLargerFrame_reads_scheme

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondOriginalVNamedBridgeNative
