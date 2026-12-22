import HROriginalKMResidualAmbientRawTriple
import Mathlib.AlgebraicGeometry.Gluing

/-!
The native Scheme gluing of the literal sixteen affine charts of the
four original projective ratio factors over the old v chart.  The
boxed pair/triple rings are the actual localizations before the graph
ideals; the formal graph-in-ambient comparison is a separate step.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualAmbientNativeGlue

open W4Universal HROriginalResidualAmbientFrameSlots HROriginalResidualAmbientRawTriple
open HROriginalResidualAmbientNativeOpens HROriginalResidualAmbientRingTransport
universe u
variable (K : Type u) [Field K]

attribute [local instance] nativeAmbientIncl_open

theorem ambientTriple_isPullback (f g h : Frame) :
    IsPullback
      (nativeAmbientRestriction K (frameDiff f g) (frameTriple f g h) Finset.subset_union_left)
      (nativeAmbientRestriction K (frameDiff f h) (frameTriple f g h) Finset.subset_union_right)
      (ambientFrameF K f g) (ambientFrameF K f h) :=
  nativeAmbient_union_pullback K (frameDiff f g) (frameDiff f h)

def ambientTripleIso (f g h : Frame) :
    nativeAmbientSlotScheme K (frameTriple f g h) ≅ pullback (ambientFrameF K f g) (ambientFrameF K f h) :=
  (ambientTriple_isPullback K f g h).isoPullback

theorem ambientTripleIso_fst (f g h : Frame) :
    (ambientTripleIso K f g h).hom ≫ pullback.fst (ambientFrameF K f g) (ambientFrameF K f h) =
      nativeAmbientRestriction K (frameDiff f g) (frameTriple f g h) Finset.subset_union_left :=
  (ambientTriple_isPullback K f g h).isoPullback_hom_fst

theorem ambientTripleIso_snd (f g h : Frame) :
    (ambientTripleIso K f g h).hom ≫ pullback.snd (ambientFrameF K f g) (ambientFrameF K f h) =
      nativeAmbientRestriction K (frameDiff f h) (frameTriple f g h) Finset.subset_union_right :=
  (ambientTriple_isPullback K f g h).isoPullback_hom_snd

def ambientNativeCycle (f g h : Frame) :
    pullback (ambientFrameF K f g) (ambientFrameF K f h) ⟶
      pullback (ambientFrameF K g h) (ambientFrameF K g f) :=
  (ambientTripleIso K f g h).inv ≫ ambientRawCycle K f g h ≫ (ambientTripleIso K g h f).hom

theorem ambientNativeCycle_fac (f g h : Frame) :
    ambientNativeCycle K f g h ≫ pullback.snd (ambientFrameF K g h) (ambientFrameF K g f) =
      pullback.fst (ambientFrameF K f g) (ambientFrameF K f h) ≫ ambientFrameT K f g := by
  calc
    _ = (ambientTripleIso K f g h).inv ≫ ambientRawCycle K f g h ≫
        nativeAmbientRestriction K (frameDiff g f) (frameTriple g h f) Finset.subset_union_right := by
      simp only [ambientNativeCycle, Category.assoc, ambientTripleIso_snd]
    _ = (ambientTripleIso K f g h).inv ≫
        nativeAmbientRestriction K (frameDiff f g) (frameTriple f g h) Finset.subset_union_left ≫ ambientFrameT K f g :=
      congrArg (fun a => (ambientTripleIso K f g h).inv ≫ a) (ambientRawCycle_fac K f g h)
    _ = _ := by
      rw [← ambientTripleIso_fst K f g h]
      simp

theorem ambientNativeCycle_cocycle (f g h : Frame) :
    ambientNativeCycle K f g h ≫ ambientNativeCycle K g h f ≫ ambientNativeCycle K h f g = 𝟙 _ := by
  calc
    _ = (ambientTripleIso K f g h).inv ≫
        (ambientRawCycle K f g h ≫ ambientRawCycle K g h f ≫ ambientRawCycle K h f g) ≫
        (ambientTripleIso K f g h).hom := by
      simp only [ambientNativeCycle, Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by rw [ambientRawCycle_cocycle]; simp

def literalResidualAmbientGlueData : Scheme.GlueData.{u} where
  toGlueData :=
    { J := ULift.{u} Frame
      U := fun _ => nativeAmbientChart K
      V := fun i => nativeAmbientSlotScheme K (frameDiff i.1.down i.2.down)
      f := fun i j => ambientFrameF K i.down j.down
      f_mono := fun _ _ => inferInstance
      f_hasPullback := fun _ _ _ => inferInstance
      f_id := fun i => ambientFrameF_id K i.down
      t := fun i j => ambientFrameT K i.down j.down
      t_id := fun i => ambientFrameT_id K i.down
      t' := fun i j k => ambientNativeCycle K i.down j.down k.down
      t_fac := fun i j k => ambientNativeCycle_fac K i.down j.down k.down
      cocycle := fun i j k => ambientNativeCycle_cocycle K i.down j.down k.down }
  f_open := fun i j => nativeAmbientIncl_open K (frameDiff i.down j.down)

abbrev literalVResidualAmbient : Scheme.{u} := (literalResidualAmbientGlueData K).glued

def literalVResidualAmbientIncl (f : Frame) : nativeAmbientChart K ⟶ literalVResidualAmbient K :=
  (literalResidualAmbientGlueData K).ι (ULift.up f)

theorem literalVResidualAmbientIncl_open (f : Frame) : IsOpenImmersion (literalVResidualAmbientIncl K f) :=
  (literalResidualAmbientGlueData K).ι_isOpenImmersion (ULift.up f)

theorem literalVResidualAmbientCover (x : literalVResidualAmbient K) :
    ∃ (f : Frame) (y : nativeAmbientChart K), (literalVResidualAmbientIncl K f).base y = x := by
  obtain ⟨f, y, h⟩ := (literalResidualAmbientGlueData K).ι_jointly_surjective x
  exact ⟨f.down, y, h⟩

theorem literalVResidualAmbientPairPullback (f g : Frame) :
    IsPullback (ambientFrameF K f g) (ambientFrameT K f g ≫ ambientFrameF K g f)
      (literalVResidualAmbientIncl K f) (literalVResidualAmbientIncl K g) :=
  ⟨⟨((literalResidualAmbientGlueData K).vPullbackCone (ULift.up f) (ULift.up g)).condition⟩,
    ⟨(literalResidualAmbientGlueData K).vPullbackConeIsLimit (ULift.up f) (ULift.up g)⟩⟩

#print axioms ambientTriple_isPullback
#print axioms ambientNativeCycle_fac
#print axioms ambientNativeCycle_cocycle
#print axioms literalResidualAmbientGlueData
#print axioms literalVResidualAmbientIncl_open
#print axioms literalVResidualAmbientCover
#print axioms literalVResidualAmbientPairPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualAmbientNativeGlue
