import HigherReconstruction.HR67SameFOriginalClosedFibreAffineWindowTriple
import HigherReconstruction.HR67SameFOriginalReducedClosedFibreBasicWindowsCover

/-! A basic index t of the original ordered pair, with the actual
window contained in the third old chart, supplies a single reduced
source for the triple rotation. The entry and exit use the same
affine presentation and the same radical quotient.

For a global F_red, these are comparisons on the original ordinary
triple. One still needs reduced open overlap objects with the actual
maps to both reduced charts, and a scheme gluing or an identified
global reduction of the original F. Point coverage of the ordinary
pair by reduced sources does not supply that gluing. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b c : Fin (nativeSameFFiniteAffineSize X))
  (t : nativeSameFFiniteOldPairBasicIndex X a b)
  (hc : nativeSameFFiniteOldPairBasicOpen X a b t ≤ nativeSameFFiniteAffineOpen X c)

local instance nativeSameFTripleReductionChartCommRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

def nativeSameFOriginalClosedFibreBasicIndex_affineIso :
    Spec (CommRingCat.of (Localization.Away t.val)) ≅
      (nativeSameFFiniteOldPairBasicOpen X a b t : Scheme) := by
  let j := nativeSameFFiniteAffineOldIncl X a
  letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X a
  exact nativeActualPrincipalOpenIso j (nativeSameFFiniteOldPairBasicOpen X a b t) t.val
    (nativeActualChartBasicOpen_le j t.val) (nativeActualChartBasicOpen_preimage j t.val)

abbrev nativeSameFOriginalClosedFibreBasicIndex_toTriple :
    nativeSameFOriginalClosedFibreAffineWindow f (nativeSameFFiniteOldPairBasicOpen X a b t) ⟶
      newTriple (nativeSameFOriginalClosedFibreAtlasData f) a b c :=
  nativeSameFOriginalClosedFibreAffineWindow_toTriple f _ a b c
    (nativeSameFFiniteOldPairBasicOpen_le_left X a b t)
    (nativeSameFFiniteOldPairBasicOpen_le_right X a b t) hc
    (nativeSameFOriginalClosedFibreBasicIndex_affineIso a b t)

theorem nativeSameFOriginalClosedFibreBasicIndex_toTriple_first :
    nativeSameFOriginalClosedFibreBasicIndex_toTriple f a b c t hc ≫
      pullback.fst (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b)
        (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a c) =
    nativeSameFOriginalClosedFibreBasicIndex_toPair f a b t := by
  let D := nativeSameFOriginalClosedFibreAtlasData f
  let W := nativeSameFFiniteOldPairBasicOpen X a b t
  let ha : W ≤ nativeSameFFiniteAffineOpen X a := nativeSameFFiniteOldPairBasicOpen_le_left X a b t
  let hb : W ≤ nativeSameFFiniteAffineOpen X b := nativeSameFFiniteOldPairBasicOpen_le_right X a b t
  let eW := nativeSameFOriginalClosedFibreBasicIndex_affineIso a b t
  let p := newPairLeft D a b
  let m := nativeSameFOriginalClosedFibreBasicIndex_toPair f a b t
  let w := nativeSameFOriginalClosedFibreWindow_toPair f W a b ha hb eW
  let l := nativeSameFOriginalClosedFibreWindowLeg f W a ha
  have h₁ : w ≫ p = l := nativeSameFOriginalClosedFibreWindow_toPair_left f W a b ha hb eW
  have h₂ : m ≫ p = l := nativeSameFOriginalClosedFibreBasicWindow_toPair_left f a b t.val hb
  calc
    _ = w := nativeSameFOriginalClosedFibreAffineWindow_toTriple_fst f W a b c ha hb hc eW
    _ = m := (cancel_mono p).mp (h₁.trans h₂.symm)

theorem nativeSameFOriginalReducedClosedFibreBasicIndex_toTriple_first :
    (Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f
        (nativeSameFFiniteOldPairBasicOpen X a b t))) ≫
      nativeSameFOriginalClosedFibreBasicIndex_toTriple f a b c t hc) ≫
        pullback.fst (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b)
          (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a c) =
    nativeSameFOriginalReducedClosedFibreBasicIndex_toPair f a b t := by
  let rW := Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f
    (nativeSameFFiniteOldPairBasicOpen X a b t)))
  change (rW ≫ nativeSameFOriginalClosedFibreBasicIndex_toTriple f a b c t hc) ≫
      pullback.fst (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b)
        (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a c) =
    rW ≫ nativeSameFOriginalClosedFibreBasicIndex_toPair f a b t
  rw [Category.assoc, nativeSameFOriginalClosedFibreBasicIndex_toTriple_first f a b c t hc]

theorem nativeSameFOriginalReducedClosedFibreBasicIndex_toTriple_rotate :
    (Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f
        (nativeSameFFiniteOldPairBasicOpen X a b t))) ≫
      nativeSameFOriginalClosedFibreBasicIndex_toTriple f a b c t hc) ≫
        newTripleRotate (nativeSameFOriginalClosedFibreAtlasData f) a b c =
    Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f
        (nativeSameFFiniteOldPairBasicOpen X a b t))) ≫
      nativeSameFOriginalClosedFibreAffineWindow_toTriple f (nativeSameFFiniteOldPairBasicOpen X a b t) b c a
        (nativeSameFFiniteOldPairBasicOpen_le_right X a b t) hc
        (nativeSameFFiniteOldPairBasicOpen_le_left X a b t)
        (nativeSameFOriginalClosedFibreBasicIndex_affineIso a b t) := by
  let W := nativeSameFFiniteOldPairBasicOpen X a b t
  let ha : W ≤ nativeSameFFiniteAffineOpen X a := nativeSameFFiniteOldPairBasicOpen_le_left X a b t
  let hb : W ≤ nativeSameFFiniteAffineOpen X b := nativeSameFFiniteOldPairBasicOpen_le_right X a b t
  let eW := nativeSameFOriginalClosedFibreBasicIndex_affineIso a b t
  let D := nativeSameFOriginalClosedFibreAtlasData f
  let rW := Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f W))
  change (rW ≫ nativeSameFOriginalClosedFibreAffineWindow_toTriple f W a b c ha hb hc eW) ≫
      newTripleRotate D a b c =
    rW ≫ nativeSameFOriginalClosedFibreAffineWindow_toTriple f W b c a hb hc ha eW
  rw [Category.assoc, nativeSameFOriginalClosedFibreAffineWindow_toTriple_rotate f W a b c ha hb hc eW]

#print axioms nativeSameFOriginalClosedFibreBasicIndex_toTriple_first
#print axioms nativeSameFOriginalReducedClosedFibreBasicIndex_toTriple_first
#print axioms nativeSameFOriginalReducedClosedFibreBasicIndex_toTriple_rotate
end HigherReconstruction.D5ActualAffine
end
