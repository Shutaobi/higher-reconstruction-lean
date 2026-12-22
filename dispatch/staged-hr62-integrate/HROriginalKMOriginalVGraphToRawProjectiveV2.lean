import HROriginalKMOriginalVGraphNativeGlue
import HROriginalKMResidualAmbientNativeGlue

/-!
The independently glued actual v graph maps to the independently
glued original raw ambient, with the literal quotient anchor in
every original projective frame.  No five-pivot comparison is used.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphToRawProjective

open W4Universal UniversalResidual
open HROriginalResidualAmbientFrameSlots HROriginalResidualAmbientNativeOpens
open HROriginalResidualAmbientRawTriple HROriginalResidualAmbientNativeGlue
open HROriginalKMOriginalVGraphAmbientSquare HROriginalKMOriginalVGraphRawTriple HROriginalKMOriginalVGraphNativeGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem literalVGraphAmbient_compatible (f g : Frame) :
    graphFrameF K f g ≫ graphFrameToRawAmbient K f ≫ literalVResidualAmbientIncl K f =
      graphFrameT K f g ≫ graphFrameF K g f ≫ graphFrameToRawAmbient K g ≫ literalVResidualAmbientIncl K g := by
  calc
    _ = graphPairToAmbient K f g ≫ ambientFrameF K f g ≫ literalVResidualAmbientIncl K f := by
      simpa only [Category.assoc] using congrArg (fun m => m ≫ literalVResidualAmbientIncl K f)
        (graphFrameSlot_over_rawAmbient K f (frameDiff f g))
    _ = graphPairToAmbient K f g ≫ ambientFrameT K f g ≫ ambientFrameF K g f ≫ literalVResidualAmbientIncl K g := by
      rw [(literalResidualAmbientGlueData K).glue_condition (ULift.up f) (ULift.up g)]
    _ = graphFrameT K f g ≫ graphPairToAmbient K g f ≫ ambientFrameF K g f ≫ literalVResidualAmbientIncl K g := by
      simpa only [Category.assoc] using
        congrArg (fun m => m ≫ ambientFrameF K g f ≫ literalVResidualAmbientIncl K g)
          (graphPair_reads_original_ambient_switch K f g).symm
    _ = _ := by
      simpa only [Category.assoc] using
        congrArg (fun m => graphFrameT K f g ≫ m ≫ literalVResidualAmbientIncl K g)
          (graphFrameSlot_over_rawAmbient K g (frameDiff g f)).symm

def literalVGraphToRawProjective : literalVGraph K ⟶ literalVResidualAmbient K := by
  fapply Multicoequalizer.desc
  · exact fun f => graphFrameToRawAmbient K f.down ≫ literalVResidualAmbientIncl K f.down
  rintro ⟨⟨f⟩, ⟨g⟩⟩
  change graphFrameF K f g ≫ graphFrameToRawAmbient K f ≫ literalVResidualAmbientIncl K f =
    (graphFrameT K f g ≫ graphFrameF K g f) ≫ graphFrameToRawAmbient K g ≫ literalVResidualAmbientIncl K g
  rw [Category.assoc]
  exact literalVGraphAmbient_compatible K f g

theorem literalVGraphToRawProjective_reads (f : Frame) :
    literalVGraphIncl K f ≫ literalVGraphToRawProjective K =
      graphFrameToRawAmbient K f ≫ literalVResidualAmbientIncl K f := by
  rw [literalVGraphIncl, literalVGraphToRawProjective]
  apply Multicoequalizer.π_desc

theorem localVGraph_pastes_to_raw_frame (f g : Frame) :
    IsPullback (graphFrameF K f g)
      (graphPairToAmbient K f g ≫ ambientFrameT K f g ≫ ambientFrameF K g f)
      (literalVGraphIncl K f ≫ literalVGraphToRawProjective K)
      (literalVResidualAmbientIncl K g) := by
  rw [literalVGraphToRawProjective_reads]
  exact (graphFrameSlot_actual_pullback K f (frameDiff f g)).paste_vert
    (literalVResidualAmbientPairPullback K f g)

#print axioms literalVGraphAmbient_compatible
#print axioms literalVGraphToRawProjective_reads
#print axioms localVGraph_pastes_to_raw_frame

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphToRawProjective
