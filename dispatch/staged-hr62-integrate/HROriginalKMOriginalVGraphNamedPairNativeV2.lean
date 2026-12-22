import HROriginalKMOriginalVGraphNamedPairs
import HROriginalKMOriginalVGraphNamedCover
import HROriginalKMPullbackTransportInv

/-!
The named chart arrows and their real intersections in the original
sixteen-frame Scheme give the *same* native pair diagrams as the
five-pivot gluing.  The ambient/dense comparison was proved on the
actual ring generators in the preceding modules.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphNamedPairNative

open W4Universal UniversalResidual HROriginalResidualAmbientFrameSlots HROriginalSecondPivotBands
open HROriginalSecondOriginalVFrameUnion HROriginalSecondVAtlasPairs
open HROriginalKMOriginalVGraphNamedFrames HROriginalKMOriginalVGraphNamedPairs
open HROriginalKMOriginalVGraphNamedCover HROriginalKMOriginalVGraphRawTriple HROriginalKMOriginalVGraphNativeGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

def namedGraphPairSpecIso (i j : Fin 5) :
    vAtlasPair K i j ≅ Spec (.of (OriginalFrameSlotOpen K (namedFrame i) (frameDiff (namedFrame i) (namedFrame j)))) where
  hom := Spec.map (namedPairGraphEquiv K i j).toCommRingCatIso.hom
  inv := Spec.map (namedPairGraphEquiv K i j).toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

theorem namedGraphPairSpecIso_over_named (i j : Fin 5) :
    (namedGraphPairSpecIso K i j).hom ≫ graphFrameF K (namedFrame i) (namedFrame j) =
      vAtlasF K i j ≫ (namedGraphSpecIso K i).hom := by
  let f := namedFrame i
  let g := namedFrame j
  let J := frameDiff f g
  have h : CommRingCat.ofHom (originalFrameSlotRing K f J) ≫ (namedPairGraphEquiv K i j).toCommRingCatIso.hom =
      (namedFrameCutEquiv K i).toCommRingCatIso.hom ≫ CommRingCat.ofHom (openSwitchedPivot K i (slotBand i j)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact DFunLike.congr_fun (namedPairGraph_read_base K i j) a
  simp only [namedGraphPairSpecIso, graphFrameF, originalFrameSlotIncl, vAtlasF, pivotOpen, namedGraphSpecIso,
    ← Spec.map_comp]
  exact congrArg (fun m => Spec.map m) h

theorem namedGraphPairSpecIso_transport (i j : Fin 5) :
    (namedGraphPairSpecIso K i j).hom ≫ graphFrameT K (namedFrame i) (namedFrame j) =
      vAtlasT K i j ≫ (namedGraphPairSpecIso K j i).hom := by
  have h : CommRingCat.ofHom (graphPairRing K (namedFrame i) (namedFrame j)) ≫ (namedPairGraphEquiv K i j).toCommRingCatIso.hom =
      (namedPairGraphEquiv K j i).toCommRingCatIso.hom ≫ CommRingCat.ofHom (vAtlasTRing K i j) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact DFunLike.congr_fun (namedPairGraphTransition_exact K i j) a
  simp only [namedGraphPairSpecIso, graphFrameT, vAtlasT, ← Spec.map_comp]
  exact congrArg (fun m => Spec.map m) h

theorem actualNamedGraphPairPullback (i j : Fin 5) :
    IsPullback (vAtlasF K i j) (vAtlasT K i j ≫ vAtlasF K j i)
      (namedGraphIncl K i) (namedGraphIncl K j) := by
  refine HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPullbackTransportInv.pullback_transport_from_inverse
    (literalVGraphPairPullback K (namedFrame i) (namedFrame j))
    (namedGraphPairSpecIso K i j) (namedGraphSpecIso K i) (namedGraphSpecIso K j) (Iso.refl _)
    (namedGraphPairSpecIso_over_named K i j) ?_ ?_ ?_
  · calc
      _ = ((namedGraphPairSpecIso K i j).hom ≫ graphFrameT K (namedFrame i) (namedFrame j)) ≫
           graphFrameF K (namedFrame j) (namedFrame i) := by rw [Category.assoc]
      _ = _ := by
        rw [namedGraphPairSpecIso_transport, Category.assoc, namedGraphPairSpecIso_over_named, ← Category.assoc]
  · simp only [Iso.refl_hom, Category.comp_id, namedGraphIncl]
  · simp only [Iso.refl_hom, Category.comp_id, namedGraphIncl]

#print axioms namedGraphPairSpecIso_over_named
#print axioms namedGraphPairSpecIso_transport
#print axioms actualNamedGraphPairPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphNamedPairNative
