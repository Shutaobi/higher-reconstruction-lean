import HROriginalKMResidualAmbientRingTransport
import HROriginalKMResidualAmbientNativeOpens

/-!
Exact raw ambient Scheme pair arrows, triple restriction, and cyclic
identity for all sixteen standard projective frames.  The triangle
uses the union slot localization before passing to any graph ideal.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualAmbientRawTriple

open HROriginalResidualAmbientFrameSlots HROriginalResidualAmbientRingTransport HROriginalResidualAmbientNativeOpens
universe u
variable (K : Type u) [Field K]

private theorem reverseSubset (f g : Frame) : frameDiff g f ⊆ frameDiff f g :=
  le_of_eq (frameDiff_symm g f)

private theorem cycledSubset (f g h : Frame) : frameTriple g h f ⊆ frameTriple f g h :=
  le_of_eq (frameTriple_cycle f g h).symm

abbrev ambientFrameF (f g : Frame) : nativeAmbientSlotScheme K (frameDiff f g) ⟶ nativeAmbientChart K :=
  nativeAmbientIncl K (frameDiff f g)

def ambientFramePairRing (f g : Frame) : AmbientOverlap K (frameDiff g f) →+* AmbientOverlap K (frameDiff f g) :=
  rawAmbientTransport K (frameDiff g f) (frameDiff f g) (frameDiff f g) (reverseSubset f g)

def ambientFrameT (f g : Frame) :
    nativeAmbientSlotScheme K (frameDiff f g) ⟶ nativeAmbientSlotScheme K (frameDiff g f) :=
  Spec.map (CommRingCat.ofHom (ambientFramePairRing K f g))

theorem ambientFrameF_id (f : Frame) : IsIso (ambientFrameF K f f) := by
  unfold ambientFrameF
  rw [frameDiff_self]
  exact nativeAmbientIncl_empty_iso K

theorem ambientFrameT_id (f : Frame) : ambientFrameT K f f = 𝟙 _ := by
  have hr : ambientFramePairRing K f f = RingHom.id _ :=
    rawAmbientTransport_id K _ _ _ (frameDiff_self f)
  rw [ambientFrameT, hr]
  exact Spec.map_id _

def ambientRawCycleRing (f g h : Frame) :
    AmbientOverlap K (frameTriple g h f) →+* AmbientOverlap K (frameTriple f g h) :=
  rawAmbientTransport K (frameTriple g h f) (frameTriple f g h) (frameDiff f g) (cycledSubset f g h)

def ambientRawCycle (f g h : Frame) :
    nativeAmbientSlotScheme K (frameTriple f g h) ⟶ nativeAmbientSlotScheme K (frameTriple g h f) :=
  Spec.map (CommRingCat.ofHom (ambientRawCycleRing K f g h))

private theorem ambientRawCycle_fac_ring (f g h : Frame) :
    (ambientRawCycleRing K f g h).comp
      (ambientOverlapRefinement K (frameDiff g f) (frameTriple g h f) Finset.subset_union_right) =
    (ambientOverlapRefinement K (frameDiff f g) (frameTriple f g h) Finset.subset_union_left).comp
      (ambientFramePairRing K f g) := by
  let I := frameDiff g f
  let L := frameDiff f g
  let J := frameTriple f g h
  let J' := frameTriple g h f
  have hI : I ⊆ J' := Finset.subset_union_right
  have hL : L ⊆ J := Finset.subset_union_left
  have hk := cycledSubset f g h
  have he := reverseSubset f g
  apply RingHom.ext
  intro a
  change partialAmbientSwitch K J L
      (ambientOverlapRefinement K J' J hk (ambientOverlapRefinement K I J' hI a)) =
    ambientOverlapRefinement K L J hL
      (partialAmbientSwitch K L L (ambientOverlapRefinement K I L he a))
  have h₁ := DFunLike.congr_fun (ambientRefine_comp K I J' J hI hk) a
  have h₂ := DFunLike.congr_fun (ambientOverlapRefinement_switch K L J L hL (show L ⊆ L from le_rfl))
    (ambientOverlapRefinement K I L he a)
  have h₃ := DFunLike.congr_fun (ambientRefine_comp K I L J he hL) a
  change ambientOverlapRefinement K J' J hk (ambientOverlapRefinement K I J' hI a) =
    ambientOverlapRefinement K I J (hI.trans hk) a at h₁
  change ambientOverlapRefinement K L J hL
      (partialAmbientSwitch K L L (ambientOverlapRefinement K I L he a)) =
    partialAmbientSwitch K J L (ambientOverlapRefinement K L J hL (ambientOverlapRefinement K I L he a)) at h₂
  change ambientOverlapRefinement K L J hL (ambientOverlapRefinement K I L he a) =
    ambientOverlapRefinement K I J (he.trans hL) a at h₃
  rw [h₁, h₂, h₃]

theorem ambientRawCycle_fac (f g h : Frame) :
    ambientRawCycle K f g h ≫ nativeAmbientRestriction K (frameDiff g f) (frameTriple g h f) Finset.subset_union_right =
      nativeAmbientRestriction K (frameDiff f g) (frameTriple f g h) Finset.subset_union_left ≫ ambientFrameT K f g := by
  simp only [ambientRawCycle, nativeAmbientRestriction, ambientFrameT,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ambientRawCycle_fac_ring]

private theorem frameXor_comm (A B : Finset (Fin 4)) : switchXor A B = switchXor B A := by
  simp only [switchXor, Finset.union_comm]

private theorem ambientRawCycle_cocycle_ring (f g h : Frame) :
    (ambientRawCycleRing K f g h).comp
      ((ambientRawCycleRing K g h f).comp (ambientRawCycleRing K h f g)) = RingHom.id _ := by
  have hX : switchXor (frameDiff g h) (frameDiff f g) = frameDiff f h := by
    rw [frameXor_comm, frameDiff_xor]
  have hY : switchXor (frameDiff h f) (frameDiff f h) = ∅ := by
    rw [frameDiff_symm h f]
    simp [switchXor]
  change (rawAmbientTransport K (frameTriple g h f) (frameTriple f g h) (frameDiff f g) (cycledSubset f g h)).comp
      ((rawAmbientTransport K (frameTriple h f g) (frameTriple g h f) (frameDiff g h) (cycledSubset g h f)).comp
        (rawAmbientTransport K (frameTriple f g h) (frameTriple h f g) (frameDiff h f) (cycledSubset h f g))) = _
  rw [← RingHom.comp_assoc, rawAmbientTransport_comp K (frameTriple h f g)
    (frameTriple g h f) (frameTriple f g h) (frameDiff g h) (frameDiff f g)
    (cycledSubset g h f) (cycledSubset f g h) Finset.subset_union_left, hX]
  rw [rawAmbientTransport_comp K (frameTriple f g h) (frameTriple h f g) (frameTriple f g h)
    (frameDiff h f) (frameDiff f h) (cycledSubset h f g) _ Finset.subset_union_left]
  exact rawAmbientTransport_id K _ _ _ hY

theorem ambientRawCycle_cocycle (f g h : Frame) :
    ambientRawCycle K f g h ≫ ambientRawCycle K g h f ≫ ambientRawCycle K h f g = 𝟙 _ := by
  simp only [ambientRawCycle, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ambientRawCycle_cocycle_ring]
  exact Spec.map_id _

#print axioms ambientFrameF_id
#print axioms ambientFrameT_id
#print axioms ambientRawCycle_fac
#print axioms ambientRawCycle_cocycle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualAmbientRawTriple
