import HROriginalKMOriginalVGraphAmbientSquare
import HROriginalKMResidualAmbientNativeGlue

/-!
The same original v-side graph kernel cuts, glued in all sixteen
standard frames using their genuine native scheme overlaps.
This is an independently constructed Scheme before comparison to
the five selected pivots or the outer first/projective gluing.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphNativeGlue

open W4Universal UniversalResidual HROriginalResidualAmbientFrameSlots
open HROriginalSecondOriginalVFrameCover HROriginalSecondOriginalVFrameUnion
open HROriginalKMOriginalVGraphRawTriple HROriginalKMOriginalVGraphAmbientSquare
universe u
variable (K : Type u) [Field K]

attribute [local instance] graphFrameSlotInclusion_open

theorem graphTriple_isPullback (f g h : Frame) :
    IsPullback (originalFrameSlotMap K f (frameDiff f g) (frameTriple f g h) Finset.subset_union_left)
      (originalFrameSlotMap K f (frameDiff f h) (frameTriple f g h) Finset.subset_union_right)
      (graphFrameF K f g) (graphFrameF K f h) :=
  originalFrameSlot_union_pullback K f (frameDiff f g) (frameDiff f h)

def graphTripleIso (f g h : Frame) :
    Spec (.of (OriginalFrameSlotOpen K f (frameTriple f g h))) ≅ pullback (graphFrameF K f g) (graphFrameF K f h) :=
  (graphTriple_isPullback K f g h).isoPullback

theorem graphTripleIso_fst (f g h : Frame) :
    (graphTripleIso K f g h).hom ≫ pullback.fst (graphFrameF K f g) (graphFrameF K f h) =
      originalFrameSlotMap K f (frameDiff f g) (frameTriple f g h) Finset.subset_union_left :=
  (graphTriple_isPullback K f g h).isoPullback_hom_fst

theorem graphTripleIso_snd (f g h : Frame) :
    (graphTripleIso K f g h).hom ≫ pullback.snd (graphFrameF K f g) (graphFrameF K f h) =
      originalFrameSlotMap K f (frameDiff f h) (frameTriple f g h) Finset.subset_union_right :=
  (graphTriple_isPullback K f g h).isoPullback_hom_snd

private theorem graphFrameF_id (f : Frame) : IsIso (graphFrameF K f f) := by
  unfold graphFrameF
  rw [frameDiff_self]
  exact graphFrameSlotInclusion_empty_iso K f

variable [CharZero K]

def graphNativeCycle (f g h : Frame) :
    pullback (graphFrameF K f g) (graphFrameF K f h) ⟶
      pullback (graphFrameF K g h) (graphFrameF K g f) :=
  (graphTripleIso K f g h).inv ≫ graphRawCycle K f g h ≫ (graphTripleIso K g h f).hom

theorem graphNativeCycle_fac (f g h : Frame) :
    graphNativeCycle K f g h ≫ pullback.snd (graphFrameF K g h) (graphFrameF K g f) =
      pullback.fst (graphFrameF K f g) (graphFrameF K f h) ≫ graphFrameT K f g := by
  calc
    _ = (graphTripleIso K f g h).inv ≫ graphRawCycle K f g h ≫
        originalFrameSlotMap K g (frameDiff g f) (frameTriple g h f) Finset.subset_union_right := by
      simp only [graphNativeCycle, Category.assoc, graphTripleIso_snd]
    _ = (graphTripleIso K f g h).inv ≫
        originalFrameSlotMap K f (frameDiff f g) (frameTriple f g h) Finset.subset_union_left ≫ graphFrameT K f g :=
      congrArg (fun a => (graphTripleIso K f g h).inv ≫ a) (graphRawCycle_fac K f g h)
    _ = _ := by
      rw [← graphTripleIso_fst K f g h]
      simp

theorem graphNativeCycle_cocycle (f g h : Frame) :
    graphNativeCycle K f g h ≫ graphNativeCycle K g h f ≫ graphNativeCycle K h f g = 𝟙 _ := by
  calc
    _ = (graphTripleIso K f g h).inv ≫
        (graphRawCycle K f g h ≫ graphRawCycle K g h f ≫ graphRawCycle K h f g) ≫
        (graphTripleIso K f g h).hom := by
      simp only [graphNativeCycle, Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by rw [graphRawCycle_cocycle]; simp

def literalVGraphGlueData : Scheme.GlueData.{u} where
  toGlueData :=
    { J := ULift.{u} Frame
      U := fun f => originalVFrameScheme K f.down
      V := fun i => Spec (.of (OriginalFrameSlotOpen K i.1.down (frameDiff i.1.down i.2.down)))
      f := fun i j => graphFrameF K i.down j.down
      f_mono := fun _ _ => inferInstance
      f_hasPullback := fun _ _ _ => inferInstance
      f_id := fun i => graphFrameF_id K i.down
      t := fun i j => graphFrameT K i.down j.down
      t_id := fun i => graphFrameT_id K i.down
      t' := fun i j k => graphNativeCycle K i.down j.down k.down
      t_fac := fun i j k => graphNativeCycle_fac K i.down j.down k.down
      cocycle := fun i j k => graphNativeCycle_cocycle K i.down j.down k.down }
  f_open := fun i j => graphFrameSlotInclusion_open K i.down (frameDiff i.down j.down)

abbrev literalVGraph : Scheme.{u} := (literalVGraphGlueData K).glued

def literalVGraphIncl (f : Frame) : originalVFrameScheme K f ⟶ literalVGraph K :=
  (literalVGraphGlueData K).ι (ULift.up f)

theorem literalVGraphIncl_open (f : Frame) : IsOpenImmersion (literalVGraphIncl K f) :=
  (literalVGraphGlueData K).ι_isOpenImmersion (ULift.up f)

theorem literalVGraphCover (x : literalVGraph K) :
    ∃ (f : Frame) (y : originalVFrameScheme K f), (literalVGraphIncl K f).base y = x := by
  obtain ⟨f, y, h⟩ := (literalVGraphGlueData K).ι_jointly_surjective x
  exact ⟨f.down, y, h⟩

theorem literalVGraphPairPullback (f g : Frame) :
    IsPullback (graphFrameF K f g) (graphFrameT K f g ≫ graphFrameF K g f)
      (literalVGraphIncl K f) (literalVGraphIncl K g) :=
  ⟨⟨((literalVGraphGlueData K).vPullbackCone (ULift.up f) (ULift.up g)).condition⟩,
    ⟨(literalVGraphGlueData K).vPullbackConeIsLimit (ULift.up f) (ULift.up g)⟩⟩

#print axioms graphTriple_isPullback
#print axioms graphNativeCycle_fac
#print axioms graphNativeCycle_cocycle
#print axioms literalVGraphGlueData
#print axioms literalVGraphIncl_open
#print axioms literalVGraphCover
#print axioms literalVGraphPairPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphNativeGlue
