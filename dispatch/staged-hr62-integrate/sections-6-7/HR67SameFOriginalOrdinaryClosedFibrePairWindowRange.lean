import HigherReconstruction.HR67SameFOriginalClosedFibreNativePairWindow
import HigherReconstruction.HR67SameFOriginalOrdinaryClosedFibreFaceRange

/-! The same ordinary window's image in the original pair. The left leg
is the literal quotient face. Reflect equality of points along the actual
open-immersion left projection of the pair. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R B : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (W : X.Opens) (a b : Fin (nativeSameFFiniteAffineSize X))
  (ha : W ≤ nativeSameFFiniteAffineOpen X a)

theorem nativeSameFOriginalClosedFibreWindow_range_of_left
    (eW : Spec B ≅ (W : Scheme))
    (m : nativeSameFOriginalClosedFibreAffineWindow f W ⟶
      newPair (nativeSameFOriginalClosedFibreAtlasData f) a b)
    (hm : m ≫ newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b =
      nativeSameFOriginalClosedFibreWindowLeg f W a ha) :
    Set.range m.base =
      (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b ≫
        chartIntoOld (nativeSameFOriginalClosedFibreAtlasData f) a).base ⁻¹' (W : Set X) := by
  let D := nativeSameFOriginalClosedFibreAtlasData f
  let p : newPair D a b ⟶ D.chart a := newPairLeft D a b
  let d : nativeSameFOriginalClosedFibreAffineWindow f W ⟶ D.chart a :=
    nativeSameFOriginalClosedFibreWindowLeg f W a ha
  letI : IsOpenImmersion p := newPairLeft_open D a b
  have hm' : m ≫ p = d := hm
  have hpoint (y : nativeSameFOriginalClosedFibreAffineWindow f W) :
      p.base (m.base y) = d.base y := by
    simpa only [Scheme.comp_base_apply] using
      congrArg (fun g : nativeSameFOriginalClosedFibreAffineWindow f W ⟶ D.chart a => g.base y) hm'
  have hd : Set.range d.base = (chartIntoOld D a).base ⁻¹' (W : Set X) :=
    nativeSameFClosedFibreFaceRange_overAffine f (nativeSameFFiniteAffineOpen X a) W ha
      (nativeSameFFiniteAffineRangeIso X a) eW
  change Set.range m.base = (p ≫ chartIntoOld D a).base ⁻¹' (W : Set X)
  ext x
  constructor
  · rintro ⟨y, hy⟩
    have hyW : d.base y ∈ (chartIntoOld D a).base ⁻¹' (W : Set X) := by
      rw [← hd]
      exact ⟨y, rfl⟩
    change (p ≫ chartIntoOld D a).base x ∈ (W : Set X)
    rw [Scheme.comp_base_apply, ← hy, hpoint y]
    exact hyW
  · intro hx
    change (p ≫ chartIntoOld D a).base x ∈ (W : Set X) at hx
    have hxW : (chartIntoOld D a).base (p.base x) ∈ (W : Set X) := by
      simpa only [Scheme.comp_base_apply] using hx
    have hxD : p.base x ∈ Set.range d.base := by
      rw [hd]
      exact hxW
    obtain ⟨y, hy⟩ := hxD
    exact ⟨y, p.isOpenEmbedding.injective ((hpoint y).trans hy)⟩

theorem nativeSameFOriginalClosedFibreWindow_toPair_range
    (hb : W ≤ nativeSameFFiniteAffineOpen X b) (eW : Spec B ≅ (W : Scheme)) :
    Set.range (nativeSameFOriginalClosedFibreWindow_toPair f W a b ha hb eW).base =
      (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b ≫
        chartIntoOld (nativeSameFOriginalClosedFibreAtlasData f) a).base ⁻¹' (W : Set X) :=
  nativeSameFOriginalClosedFibreWindow_range_of_left f W a b ha eW _
    (nativeSameFOriginalClosedFibreWindow_toPair_left f W a b ha hb eW)

#print axioms nativeSameFOriginalClosedFibreWindow_range_of_left
#print axioms nativeSameFOriginalClosedFibreWindow_toPair_range
end HigherReconstruction.D5ActualAffine
end
