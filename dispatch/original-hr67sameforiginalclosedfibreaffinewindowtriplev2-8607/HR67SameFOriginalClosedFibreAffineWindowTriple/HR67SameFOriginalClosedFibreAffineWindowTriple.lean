import HigherReconstruction.HR67SameFOriginalClosedFibreNativePairWindow
import HROriginalKMNativeBaseChangeAtlasTriple

/-! One and the same ordinary affine window maps to the original triple.
All three projections are literal quotient face arrows. Rotation is forced
by these projections and does not select a new affine presentation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R B : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (W : X.Opens) (a b c : Fin (nativeSameFFiniteAffineSize X))
  (ha : W ≤ nativeSameFFiniteAffineOpen X a)
  (hb : W ≤ nativeSameFFiniteAffineOpen X b)
  (hc : W ≤ nativeSameFFiniteAffineOpen X c)

def nativeSameFOriginalClosedFibreAffineWindow_toTriple (eW : Spec B ≅ (W : Scheme)) :
    nativeSameFOriginalClosedFibreAffineWindow f W ⟶
      newTriple (nativeSameFOriginalClosedFibreAtlasData f) a b c :=
  pullback.lift
    (nativeSameFOriginalClosedFibreWindow_toPair f W a b ha hb eW)
    (nativeSameFOriginalClosedFibreWindow_toPair f W a c ha hc eW)
    ((nativeSameFOriginalClosedFibreWindow_toPair_left f W a b ha hb eW).trans
      (nativeSameFOriginalClosedFibreWindow_toPair_left f W a c ha hc eW).symm)

variable (eW : Spec B ≅ (W : Scheme))

theorem nativeSameFOriginalClosedFibreAffineWindow_toTriple_fst :
    nativeSameFOriginalClosedFibreAffineWindow_toTriple f W a b c ha hb hc eW ≫
        pullback.fst (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b)
          (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a c) =
      nativeSameFOriginalClosedFibreWindow_toPair f W a b ha hb eW :=
  pullback.lift_fst _ _ _

theorem nativeSameFOriginalClosedFibreAffineWindow_toTriple_snd :
    nativeSameFOriginalClosedFibreAffineWindow_toTriple f W a b c ha hb hc eW ≫
        pullback.snd (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b)
          (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a c) =
      nativeSameFOriginalClosedFibreWindow_toPair f W a c ha hc eW :=
  pullback.lift_snd _ _ _

theorem nativeSameFOriginalClosedFibreAffineWindow_toTriple_zero :
    nativeSameFOriginalClosedFibreAffineWindow_toTriple f W a b c ha hb hc eW ≫
      newTripleZero (nativeSameFOriginalClosedFibreAtlasData f) a b c =
        nativeSameFOriginalClosedFibreWindowLeg f W a ha := by
  simp only [newTripleZero, ← Category.assoc, nativeSameFOriginalClosedFibreAffineWindow_toTriple_fst,
    nativeSameFOriginalClosedFibreWindow_toPair_left]

theorem nativeSameFOriginalClosedFibreAffineWindow_toTriple_one :
    nativeSameFOriginalClosedFibreAffineWindow_toTriple f W a b c ha hb hc eW ≫
      newTripleOne (nativeSameFOriginalClosedFibreAtlasData f) a b c =
        nativeSameFOriginalClosedFibreWindowLeg f W b hb := by
  simp only [newTripleOne, ← Category.assoc, nativeSameFOriginalClosedFibreAffineWindow_toTriple_fst,
    nativeSameFOriginalClosedFibreWindow_toPair_right]

theorem nativeSameFOriginalClosedFibreAffineWindow_toTriple_two :
    nativeSameFOriginalClosedFibreAffineWindow_toTriple f W a b c ha hb hc eW ≫
      newTripleTwo (nativeSameFOriginalClosedFibreAtlasData f) a b c =
        nativeSameFOriginalClosedFibreWindowLeg f W c hc := by
  simp only [newTripleTwo, ← Category.assoc, nativeSameFOriginalClosedFibreAffineWindow_toTriple_snd,
    nativeSameFOriginalClosedFibreWindow_toPair_right]

theorem nativeSameFOriginalClosedFibreAffineWindow_toTriple_rotate :
    nativeSameFOriginalClosedFibreAffineWindow_toTriple f W a b c ha hb hc eW ≫
      newTripleRotate (nativeSameFOriginalClosedFibreAtlasData f) a b c =
    nativeSameFOriginalClosedFibreAffineWindow_toTriple f W b c a hb hc ha eW := by
  apply newTriple_hom_ext (nativeSameFOriginalClosedFibreAtlasData f) b c a
  · rw [Category.assoc, newTripleRotate_zero (nativeSameFOriginalClosedFibreAtlasData f) a b c,
      nativeSameFOriginalClosedFibreAffineWindow_toTriple_one f W a b c ha hb hc eW,
      nativeSameFOriginalClosedFibreAffineWindow_toTriple_zero f W b c a hb hc ha eW]
  · rw [Category.assoc, newTripleRotate_one (nativeSameFOriginalClosedFibreAtlasData f) a b c,
      nativeSameFOriginalClosedFibreAffineWindow_toTriple_two f W a b c ha hb hc eW,
      nativeSameFOriginalClosedFibreAffineWindow_toTriple_one f W b c a hb hc ha eW]
  · rw [Category.assoc, newTripleRotate_two (nativeSameFOriginalClosedFibreAtlasData f) a b c,
      nativeSameFOriginalClosedFibreAffineWindow_toTriple_zero f W a b c ha hb hc eW,
      nativeSameFOriginalClosedFibreAffineWindow_toTriple_two f W b c a hb hc ha eW]

#print axioms nativeSameFOriginalClosedFibreAffineWindow_toTriple_fst
#print axioms nativeSameFOriginalClosedFibreAffineWindow_toTriple_snd
#print axioms nativeSameFOriginalClosedFibreAffineWindow_toTriple_zero
#print axioms nativeSameFOriginalClosedFibreAffineWindow_toTriple_one
#print axioms nativeSameFOriginalClosedFibreAffineWindow_toTriple_two
#print axioms nativeSameFOriginalClosedFibreAffineWindow_toTriple_rotate
end HigherReconstruction.D5ActualAffine
end
