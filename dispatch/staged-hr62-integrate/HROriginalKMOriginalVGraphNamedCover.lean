import HROriginalKMOriginalVGraphNamedFrames
import HROriginalKMOriginalVGraphNativeGlue

/-!
The actual five named normalized pivot charts form an open cover
of the independently glued original sixteen-frame graph. Its proof
uses the exact original all-primes cutoff and the same native graph
pair maps.  Comparing the pair gluing diagrams remains a separate
condition for the two global models to be identical.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphNamedCover

open W4Universal UniversalResidual HROriginalResidualAmbientFrameSlots
open HROriginalSecondOriginalVFrameCover HROriginalSecondOriginalVFrameUnion
open HROriginalKMOriginalVGraphRawTriple HROriginalKMOriginalVGraphNativeGlue HROriginalKMOriginalVGraphNamedFrames
universe u
variable (K : Type u) [Field K] [CharZero K]

def namedGraphSpecIso (i : Fin 5) : Spec (.of (EAt K i)) ≅ originalVFrameScheme K (namedFrame i) where
  hom := Spec.map (namedFrameCutEquiv K i).toCommRingCatIso.hom
  inv := Spec.map (namedFrameCutEquiv K i).toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

def namedGraphIncl (i : Fin 5) : Spec (.of (EAt K i)) ⟶ literalVGraph K :=
  (namedGraphSpecIso K i).hom ≫ literalVGraphIncl K (namedFrame i)

theorem namedGraphIncl_open (i : Fin 5) : IsOpenImmersion (namedGraphIncl K i) := by
  letI := literalVGraphIncl_open K (namedFrame i)
  unfold namedGraphIncl
  infer_instance

private theorem originalGraphPair_named_range (f : Frame) (i : Fin 5) :
    Set.range (graphFrameF K f (namedFrame i)).base = Set.range (originalVFramePatchIncl K f i).base := by
  have hr : Set.range (graphFrameF K f (namedFrame i)).base =
      (↑(PrimeSpectrum.basicOpen (originalFrameSlotDenominator K f (frameDiff f (namedFrame i)))) :
        Set (PrimeSpectrum (ActualOriginalVFrameCut K f))) :=
    PrimeSpectrum.localization_away_comap_range (OriginalFrameSlotOpen K f (frameDiff f (namedFrame i)))
      (originalFrameSlotDenominator K f (frameDiff f (namedFrame i)))
  rw [hr, originalVFramePatch_range, actualOriginalVFramePivotDenominator_switch]
  rfl

theorem namedGraphCover (x : literalVGraph K) :
    ∃ (i : Fin 5) (y : Spec (.of (EAt K i))), (namedGraphIncl K i).base y = x := by
  obtain ⟨f, y, hy⟩ := literalVGraphCover K x
  obtain ⟨i, z, hz⟩ := originalVFramePatch_covers K f y
  have hR : y ∈ Set.range (graphFrameF K f (namedFrame i)).base := by
    rw [originalGraphPair_named_range]
    exact ⟨z, hz⟩
  obtain ⟨w, hw⟩ := hR
  let g := namedFrame i
  let t := graphFrameT K f g ≫ graphFrameF K g f
  let a := t.base w
  let e := namedGraphSpecIso K i
  have he : e.hom.base (e.inv.base a) = a := by
    rw [← Scheme.comp_base_apply, e.inv_hom_id]
    rfl
  have hw' : (graphFrameF K f g).base w = y := hw
  have hPair := (literalVGraphPairPullback K f g).w
  refine ⟨i, e.inv.base a, ?_⟩
  calc
    _ = (literalVGraphIncl K g).base a := by
      rw [namedGraphIncl, Scheme.comp_base_apply]
      exact congrArg (fun u : originalVFrameScheme K g => (literalVGraphIncl K g).base u) he
    _ = (literalVGraphIncl K f).base ((graphFrameF K f g).base w) := by
      change (literalVGraphIncl K g).base (t.base w) = _
      rw [← Scheme.comp_base_apply, ← Scheme.comp_base_apply]
      exact congrArg (fun m => m.base w) hPair.symm
    _ = x := (congrArg (fun u : originalVFrameScheme K f => (literalVGraphIncl K f).base u) hw').trans hy

def namedGraphOpenCover : Scheme.OpenCover (literalVGraph K) :=
  Scheme.Cover.mkOfCovers (Fin 5) (fun i => Spec (.of (EAt K i))) (namedGraphIncl K)
    (namedGraphCover K) (namedGraphIncl_open K)

#print axioms namedGraphIncl_open
#print axioms namedGraphCover
#print axioms namedGraphOpenCover

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphNamedCover
