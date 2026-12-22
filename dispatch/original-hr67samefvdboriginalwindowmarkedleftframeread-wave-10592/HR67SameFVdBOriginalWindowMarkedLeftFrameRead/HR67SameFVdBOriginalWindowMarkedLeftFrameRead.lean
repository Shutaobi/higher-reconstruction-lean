import HigherReconstruction.HR67SameFVdBOriginalMarkedWindowOriginCartesian
import HigherReconstruction.HR67NativeMarkedP1OOneGlued

/-! On the actual reduced fibre window, the selected local Cartier
equation reads in the left frame as the literal marked homogeneous
coordinate T₁/T₀. The ordinary section maps are the actual Scheme
maps on every open. The second result applies this read to the left
projection of the actual native O(1) sheaf; it does not assume a
chosen divisor on X or a global comparison of its line bundle. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (i : Fin (nativeSameFFiniteAffineSize X))
  (W : X.Opens) (hW : W ≤ nativeSameFFiniteAffineOpen X i)
  (e : nativeSameFOriginalReducedClosedFibreGlued f ≅ markedP1 (NativeSameFClosedResidueRing R))
  (H : Set.range (nativeSameFVdBLocalReducedLineMap f i W hW e).base ⊆
    Set.range (lineInclude (NativeSameFClosedResidueRing R) false).base)

local instance sameFVdBMarkedSectionChartRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

theorem nativeSameFVdBOriginalWindow_leftMarkedSection_read
    (z : chartRing W) (hz : nativeSameFReducedClosedFibreQuotient f W z =
      nativeSameFVdBLocalReducedParameter f i W hW e H)
    (U : (lineAffine (NativeSameFClosedResidueRing R)).Opens) :
    let κ := NativeSameFClosedResidueRing R
    let A := CommRingCat.of (LineAffineRing κ)
    let B := nativeSameFVdBLocalReducedChartRing f W
    let p := nativeSameFVdBLocalLineProjection f i W hW e H
    ((p.app U).hom ((StructureSheaf.toOpen A U).hom (lineX κ))) =
      (StructureSheaf.toOpen B (p ⁻¹ᵁ U)).hom
        (nativeSameFReducedClosedFibreQuotient f W z) := by
  let κ := NativeSameFClosedResidueRing R
  let A := CommRingCat.of (LineAffineRing κ)
  let B := nativeSameFVdBLocalReducedChartRing f W
  let p := nativeSameFVdBLocalLineProjection f i W hW e H
  let g := nativeSameFVdBLocalLeftLineCoordinateRead f i W hW e H
  let q := nativeSameFReducedClosedFibreQuotient f W
  have hg : g.hom (lineX κ) = q z :=
    (nativeSameFVdBLocalLeftLineCoordinateRead_X f i W hW e H).trans hz.symm
  have hp : Spec.map g = p := nativeSameFVdBLocalLeftLineCoordinateRead_Spec f i W hW e H
  have read (k : Spec B ⟶ Spec A) (hk : k = Spec.map g) :
      (k.app U).hom ((StructureSheaf.toOpen A U).hom (lineX κ)) =
        (StructureSheaf.toOpen B (k ⁻¹ᵁ U)).hom (q z) := by
    subst k
    let V := Spec.map g ⁻¹ᵁ U
    have h : StructureSheaf.toOpen A U ≫ (Spec.map g).app U =
        g ≫ StructureSheaf.toOpen B V := by
      rw [Spec.map_app]
      exact StructureSheaf.toOpen_comp_comap g.hom U
    exact (congrArg (fun k : A ⟶ Γ(Spec B, V) => k.hom (lineX κ)) h).trans
      (congrArg (fun y : B => (StructureSheaf.toOpen B V).hom y) hg)
  exact read p hp.symm

theorem nativeSameFVdBOriginalWindow_OOneLeftProjection_read
    (z : chartRing W) (hz : nativeSameFReducedClosedFibreQuotient f W z =
      nativeSameFVdBLocalReducedParameter f i W hW e H)
    (V : (markedP1 (NativeSameFClosedResidueRing R)).Opens)
    (s : chartSections V (nativeSameFMarkedP1OOneGlued (NativeSameFClosedResidueRing R))) :
    let κ := NativeSameFClosedResidueRing R
    let U := lineInclude κ false ⁻¹ᵁ V
    let A := CommRingCat.of (LineAffineRing κ)
    let B := nativeSameFVdBLocalReducedChartRing f W
    let p := nativeSameFVdBLocalLineProjection f i W hW e H
    let left := (show Γ(lineAffine κ, U) from
      (nativeSameFMarkedP1OOneLeftFrame κ).val.app (op V) s)
    left = (StructureSheaf.toOpen A U).hom (lineX κ) →
      (p.app U).hom left = (StructureSheaf.toOpen B (p ⁻¹ᵁ U)).hom
        (nativeSameFReducedClosedFibreQuotient f W z) := by
  dsimp only
  intro hs
  rw [hs]
  exact nativeSameFVdBOriginalWindow_leftMarkedSection_read f i W hW e H z hz _

#print axioms nativeSameFVdBOriginalWindow_leftMarkedSection_read
#print axioms nativeSameFVdBOriginalWindow_OOneLeftProjection_read
end HigherReconstruction.D5ActualAffine
end
