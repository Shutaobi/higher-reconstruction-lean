import HigherReconstruction.HR67SameFOriginalOrdinaryClosedFibreBasicWindowsCover
import HigherReconstruction.HR67SameFReducedClosedFibreFaceRead

/-! The two original legs of an indexed ordinary pair window commute
with the literal chart reductions. No window coverage, reduction of the
target pair, or comparison with a different closed fibre is assumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R)

local instance nativeSameFPairReductionFaceChartCommRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

private theorem nativeSameFOriginalPairWindowFaceSpec_reduction_square
    (U W : X.Opens) (h : W ≤ U) :
    Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f W)) ≫
      Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreFaceRead f U W h)) =
    Spec.map (CommRingCat.ofHom (nativeSameFReducedClosedFibreFaceRead f U W h)) ≫
      Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f U)) := by
  let rU := CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f U)
  let rW := CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f W)
  let dQ := CommRingCat.ofHom (nativeSameFClosedFibreFaceRead f U W h)
  let dR := CommRingCat.ofHom (nativeSameFReducedClosedFibreFaceRead f U W h)
  have hRing : rU ≫ dR = dQ ≫ rW :=
    CommRingCat.hom_ext (nativeSameFReducedClosedFibreFaceRead_reduction_square f U W h)
  change Spec.map rW ≫ Spec.map dQ = Spec.map dR ≫ Spec.map rU
  rw [← Spec.map_comp, ← Spec.map_comp, hRing]

variable [CompactSpace X] (a b : Fin (nativeSameFFiniteAffineSize X))
  (t : nativeSameFFiniteOldPairBasicIndex X a b)

theorem nativeSameFOriginalClosedFibreBasicIndex_reduction_left :
    (Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f
        (nativeSameFFiniteOldPairBasicOpen X a b t))) ≫
      nativeSameFOriginalClosedFibreBasicIndex_toPair f a b t) ≫
        newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b =
    Spec.map (CommRingCat.ofHom (nativeSameFReducedClosedFibreFaceRead f
        (nativeSameFFiniteAffineOpen X a) (nativeSameFFiniteOldPairBasicOpen X a b t)
        (nativeSameFFiniteOldPairBasicOpen_le_left X a b t))) ≫
      Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f
        (nativeSameFFiniteAffineOpen X a))) := by
  let W := nativeSameFFiniteOldPairBasicOpen X a b t
  let ha : W ≤ nativeSameFFiniteAffineOpen X a := nativeSameFFiniteOldPairBasicOpen_le_left X a b t
  let hb : W ≤ nativeSameFFiniteAffineOpen X b := nativeSameFFiniteOldPairBasicOpen_le_right X a b t
  let D := nativeSameFOriginalClosedFibreAtlasData f
  let m := nativeSameFOriginalClosedFibreBasicIndex_toPair f a b t
  let rW := Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f W))
  let l := nativeSameFOriginalClosedFibreWindowLeg f W a ha
  have h : m ≫ newPairLeft D a b = l :=
    nativeSameFOriginalClosedFibreBasicWindow_toPair_left f a b t.val hb
  calc
    (rW ≫ m) ≫ newPairLeft D a b = rW ≫ l := by rw [Category.assoc, h]
    _ = _ := nativeSameFOriginalPairWindowFaceSpec_reduction_square f (nativeSameFFiniteAffineOpen X a) W ha

theorem nativeSameFOriginalClosedFibreBasicIndex_reduction_right :
    (Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f
        (nativeSameFFiniteOldPairBasicOpen X a b t))) ≫
      nativeSameFOriginalClosedFibreBasicIndex_toPair f a b t) ≫
        newPairRight (nativeSameFOriginalClosedFibreAtlasData f) a b =
    Spec.map (CommRingCat.ofHom (nativeSameFReducedClosedFibreFaceRead f
        (nativeSameFFiniteAffineOpen X b) (nativeSameFFiniteOldPairBasicOpen X a b t)
        (nativeSameFFiniteOldPairBasicOpen_le_right X a b t))) ≫
      Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f
        (nativeSameFFiniteAffineOpen X b))) := by
  let W := nativeSameFFiniteOldPairBasicOpen X a b t
  let hb : W ≤ nativeSameFFiniteAffineOpen X b := nativeSameFFiniteOldPairBasicOpen_le_right X a b t
  let D := nativeSameFOriginalClosedFibreAtlasData f
  let m := nativeSameFOriginalClosedFibreBasicIndex_toPair f a b t
  let rW := Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f W))
  let rr := nativeSameFOriginalClosedFibreWindowLeg f W b hb
  have h : m ≫ newPairRight D a b = rr :=
    nativeSameFOriginalClosedFibreBasicWindow_toPair_right f a b t.val hb
  calc
    (rW ≫ m) ≫ newPairRight D a b = rW ≫ rr := by rw [Category.assoc, h]
    _ = _ := nativeSameFOriginalPairWindowFaceSpec_reduction_square f (nativeSameFFiniteAffineOpen X b) W hb

#print axioms nativeSameFOriginalClosedFibreBasicIndex_reduction_left
#print axioms nativeSameFOriginalClosedFibreBasicIndex_reduction_right
end HigherReconstruction.D5ActualAffine
end
