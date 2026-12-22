import HROriginalKMOriginalVGraphTransport
import HROriginalKMResidualAmbientRawTriple

/-!
Native arbitrary-frame graph pair and triple transitions come from
the same literal linear-coordinate ambient and original kernel cut.
The cyclic identities are those on the same original cut, not ones
chosen by the five named pivot atlas.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphRawTriple

open W4Universal UniversalResidual HROriginalResidualAmbientFrameSlots HROriginalResidualAmbientNativeOpens
open HROriginalSecondOriginalVFrameCover HROriginalSecondOriginalVFrameUnion
open HROriginalResidualAmbientRawTriple HROriginalKMOriginalVGraphTransport HROriginalKMOriginalVGraphAmbientRead
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem reverseSubset (f g : Frame) : frameDiff g f ⊆ frameDiff f g :=
  le_of_eq (frameDiff_symm g f)

private theorem cycleSubset (f g h : Frame) : frameTriple g h f ⊆ frameTriple f g h :=
  le_of_eq (frameTriple_cycle f g h).symm

private theorem cycleSwitchSubset (f g h : Frame) : frameDiff g f ⊆ frameTriple f g h :=
  (reverseSubset f g).trans Finset.subset_union_left

abbrev graphFrameF (f g : Frame) :
    Spec (.of (OriginalFrameSlotOpen K f (frameDiff f g))) ⟶ originalVFrameScheme K f :=
  originalFrameSlotIncl K f (frameDiff f g)

def graphPairRing (f g : Frame) :
    OriginalFrameSlotOpen K g (frameDiff g f) →+* OriginalFrameSlotOpen K f (frameDiff f g) :=
  originalGraphTransport K g f (frameDiff g f) (frameDiff f g) (reverseSubset f g) (reverseSubset f g)

def graphFrameT (f g : Frame) :
    Spec (.of (OriginalFrameSlotOpen K f (frameDiff f g))) ⟶ Spec (.of (OriginalFrameSlotOpen K g (frameDiff g f))) :=
  Spec.map (CommRingCat.ofHom (graphPairRing K f g))

theorem graphFrameT_id (f : Frame) : graphFrameT K f f = 𝟙 _ := by
  have hRing : graphPairRing K f f = RingHom.id _ := originalGraphTransport_diag K f _ _ _
  rw [graphFrameT, hRing]
  exact Spec.map_id _

def graphRawCycleRing (f g h : Frame) :
    OriginalFrameSlotOpen K g (frameTriple g h f) →+* OriginalFrameSlotOpen K f (frameTriple f g h) :=
  originalGraphTransport K g f (frameTriple g h f) (frameTriple f g h)
    (cycleSubset f g h) (cycleSwitchSubset f g h)

def graphRawCycle (f g h : Frame) :
    Spec (.of (OriginalFrameSlotOpen K f (frameTriple f g h))) ⟶
      Spec (.of (OriginalFrameSlotOpen K g (frameTriple g h f))) :=
  Spec.map (CommRingCat.ofHom (graphRawCycleRing K f g h))

private theorem graphRawCycle_fac_ring (f g h : Frame) :
    (graphRawCycleRing K f g h).comp
      (originalFrameSlotRestrict K g (frameDiff g f) (frameTriple g h f) Finset.subset_union_right) =
    (originalFrameSlotRestrict K f (frameDiff f g) (frameTriple f g h) Finset.subset_union_left).comp
      (graphPairRing K f g) := by
  unfold graphRawCycleRing graphPairRing
  rw [originalGraphTransport_after_refine, originalGraphTransport_before_refine]

theorem graphRawCycle_fac (f g h : Frame) :
    graphRawCycle K f g h ≫
      originalFrameSlotMap K g (frameDiff g f) (frameTriple g h f) Finset.subset_union_right =
    originalFrameSlotMap K f (frameDiff f g) (frameTriple f g h) Finset.subset_union_left ≫ graphFrameT K f g := by
  simp only [graphRawCycle, originalFrameSlotMap, graphFrameT, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, graphRawCycle_fac_ring]

private theorem graphRawCycle_cocycle_ring (f g h : Frame) :
    (graphRawCycleRing K f g h).comp ((graphRawCycleRing K g h f).comp (graphRawCycleRing K h f g)) =
      RingHom.id _ := by
  have hh : frameDiff h f ⊆ frameTriple f g h := by
    rw [frameDiff_symm h f]
    exact Finset.subset_union_right
  let t₁ := cycleSubset h f g
  let t₂ := cycleSubset g h f
  let t₃ := cycleSubset f g h
  let h₁ := cycleSwitchSubset h f g
  let h₂ := cycleSwitchSubset g h f
  let h₃ := cycleSwitchSubset f g h
  change (originalGraphTransport K g f (frameTriple g h f) (frameTriple f g h) t₃ h₃).comp
      ((originalGraphTransport K h g (frameTriple h f g) (frameTriple g h f) t₂ h₂).comp
        (originalGraphTransport K f h (frameTriple f g h) (frameTriple h f g) t₁ h₁)) = _
  rw [← RingHom.comp_assoc]
  rw [originalGraphTransport_comp K h g f (frameTriple h f g) (frameTriple g h f) (frameTriple f g h)
    t₂ t₃ h₂ h₃ hh]
  have hff : frameDiff f f ⊆ frameTriple f g h := by
    rw [frameDiff_self]
    exact Finset.empty_subset _
  rw [originalGraphTransport_comp K f h f (frameTriple f g h) (frameTriple h f g)
    (frameTriple f g h) t₁ (t₂.trans t₃) h₁ hh hff]
  exact originalGraphTransport_diag K f _ _ hff

theorem graphRawCycle_cocycle (f g h : Frame) :
    graphRawCycle K f g h ≫ graphRawCycle K g h f ≫ graphRawCycle K h f g = 𝟙 _ := by
  simp only [graphRawCycle, ← Spec.map_comp, ← CommRingCat.ofHom_comp, graphRawCycle_cocycle_ring]
  exact Spec.map_id _

def graphPairToAmbient (f g : Frame) :
    Spec (.of (OriginalFrameSlotOpen K f (frameDiff f g))) ⟶ nativeAmbientSlotScheme K (frameDiff f g) :=
  Spec.map (CommRingCat.ofHom (originalGraphLocalizedAmbientRead K f (frameDiff f g)))

theorem graphPair_reads_original_ambient_switch (f g : Frame) :
    graphFrameT K f g ≫ graphPairToAmbient K g f = graphPairToAmbient K f g ≫ ambientFrameT K f g := by
  have hRing : (graphPairRing K f g).comp (originalGraphLocalizedAmbientRead K g (frameDiff g f)) =
      (originalGraphLocalizedAmbientRead K f (frameDiff f g)).comp (ambientFramePairRing K f g) := by
    apply RingHom.ext
    intro a
    change originalGraphTransport K g f (frameDiff g f) (frameDiff f g) (reverseSubset f g) (reverseSubset f g)
        (originalGraphLocalizedAmbientRead K g (frameDiff g f) a) =
      originalGraphLocalizedAmbientRead K f (frameDiff f g) (ambientFramePairRing K f g a)
    rw [originalGraphTransport_ambient]
    unfold ambientFramePairRing
    exact congrArg (fun J => originalGraphLocalizedAmbientRead K f (frameDiff f g)
      (HROriginalResidualAmbientRingTransport.rawAmbientTransport K (frameDiff g f) (frameDiff f g) J (reverseSubset f g) a))
      (frameDiff_symm g f)
  simp only [graphFrameT, graphPairToAmbient, ambientFrameT, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hRing]

#print axioms graphFrameT_id
#print axioms graphRawCycle_fac
#print axioms graphRawCycle_cocycle
#print axioms graphPair_reads_original_ambient_switch

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphRawTriple
