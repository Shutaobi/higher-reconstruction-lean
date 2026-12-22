import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGluedProjectiveLine
import HigherReconstruction.HR67SameFReducedClosedFibreFaceLocalization
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! One literal local equation for the degree-one marked Cartier cut.
Use a window W of the original affine chart and its own reduced
quotient. The projection to the marked affine line is the unique lift
through its fixed left chart. The parameter is the actual lineX, not
an independent element of the fibre ring. No global D₁, gluing of
principal equations on X, or choice of P₁ is asserted. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a : Fin (nativeSameFFiniteAffineSize X))
  (W : X.Opens) (hW : W ≤ nativeSameFFiniteAffineOpen X a)
  (e : nativeSameFOriginalReducedClosedFibreGlued f ≅ markedP1 (NativeSameFClosedResidueRing R))

local instance localCartierRing (V : X.Opens) : CommRing (chartRing V) :=
  CommRingCat.commRing (X.presheaf.obj (op V))

abbrev nativeSameFVdBLocalReducedChartRing : CommRingCat.{u} :=
  CommRingCat.of (NativeSameFReducedClosedFibreChartRing f W)

def nativeSameFVdBLocalReducedLineMap :
    Spec (nativeSameFVdBLocalReducedChartRing f W) ⟶ markedP1 (NativeSameFClosedResidueRing R) :=
  Spec.map (CommRingCat.ofHom (nativeSameFReducedClosedFibreFaceRead f
    (nativeSameFFiniteAffineOpen X a) W hW)) ≫
    nativeSameFOriginalReducedClosedFibreGluedChartIncl f a ≫ e.hom

variable (H : Set.range (nativeSameFVdBLocalReducedLineMap f a W hW e).base ⊆
    Set.range (lineInclude (NativeSameFClosedResidueRing R) false).base)

def nativeSameFVdBLocalLineProjection :
    Spec (nativeSameFVdBLocalReducedChartRing f W) ⟶
      Spec (CommRingCat.of (LineAffineRing (NativeSameFClosedResidueRing R))) := by
  letI : IsOpenImmersion (lineInclude (NativeSameFClosedResidueRing R) false) := lineInclude_isOpen _ _
  exact IsOpenImmersion.lift (lineInclude (NativeSameFClosedResidueRing R) false)
    (nativeSameFVdBLocalReducedLineMap f a W hW e) H

theorem nativeSameFVdBLocalLineProjection_comp :
    nativeSameFVdBLocalLineProjection f a W hW e H ≫ lineInclude (NativeSameFClosedResidueRing R) false =
      nativeSameFVdBLocalReducedLineMap f a W hW e := by
  letI : IsOpenImmersion (lineInclude (NativeSameFClosedResidueRing R) false) := lineInclude_isOpen _ _
  exact IsOpenImmersion.lift_fac (lineInclude (NativeSameFClosedResidueRing R) false)
    (nativeSameFVdBLocalReducedLineMap f a W hW e) H

def nativeSameFVdBLeftLineParameter (R : CommRingCat.{u}) [IsLocalRing R] :
    Γ(Spec (CommRingCat.of (LineAffineRing (NativeSameFClosedResidueRing R))), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (LineAffineRing (NativeSameFClosedResidueRing R)))).inv.hom
    (lineX (NativeSameFClosedResidueRing R))

def nativeSameFVdBLocalReducedParameter : NativeSameFReducedClosedFibreChartRing f W :=
  (Scheme.ΓSpecIso (nativeSameFVdBLocalReducedChartRing f W)).hom.hom
    ((nativeSameFVdBLocalLineProjection f a W hW e H).appTop.hom (nativeSameFVdBLeftLineParameter R))

theorem nativeSameFVdBLocalCartierEquation [IsDomain (chartRing W)]
    (x : Spec (nativeSameFVdBLocalReducedChartRing f W))
    (hx : x ∈ (nativeSameFVdBLocalLineProjection f a W hW e H ⁻¹ᵁ
      (Spec (CommRingCat.of (LineAffineRing (NativeSameFClosedResidueRing R)))).basicOpen
        (nativeSameFVdBLeftLineParameter R))) :
    ∃ z : chartRing W,
      nativeSameFReducedClosedFibreQuotient f W z = nativeSameFVdBLocalReducedParameter f a W hW e H ∧
      (∀ s : chartRing W, z * s = 0 → s = 0) ∧
      (Ideal.span ({z} : Set (chartRing W))).map (nativeSameFReducedClosedFibreQuotient f W) =
        Ideal.span ({nativeSameFVdBLocalReducedParameter f a W hW e H} :
          Set (NativeSameFReducedClosedFibreChartRing f W)) := by
  let B := nativeSameFVdBLocalReducedChartRing f W
  let p := nativeSameFVdBLocalLineProjection f a W hW e H
  let t := nativeSameFVdBLeftLineParameter R
  let β := p.appTop.hom t
  let iso := Scheme.ΓSpecIso B
  have hx' : x ∈ (Spec B).basicOpen β := by
    change x ∈ (Spec B).basicOpen (p.appTop.hom t)
    rw [← Scheme.preimage_basicOpen_top p t]
    exact hx
  have hβ : β ≠ 0 := by
    intro h0
    rw [h0, Scheme.basicOpen_zero] at hx'
    exact hx'
  have hcoord : nativeSameFVdBLocalReducedParameter f a W hW e H ≠ 0 := by
    intro h0
    apply hβ
    have hi : Function.Injective iso.hom.hom :=
      (ConcreteCategory.bijective_of_isIso (C := CommRingCat) iso.hom).1
    apply hi
    exact h0.trans (map_zero iso.hom.hom).symm
  let q := nativeSameFReducedClosedFibreQuotient f W
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  obtain ⟨z, hz⟩ := hq (nativeSameFVdBLocalReducedParameter f a W hW e H)
  have hne : z ≠ 0 := by
    intro h0
    apply hcoord
    rw [← hz, h0, map_zero]
  refine ⟨z, hz, fun s hs => (mul_eq_zero.mp hs).resolve_left hne, ?_⟩
  change (Ideal.span ({z} : Set (chartRing W))).map q = _
  rw [Ideal.map_span, Set.image_singleton, hz]

#print axioms nativeSameFVdBLocalLineProjection_comp
#print axioms nativeSameFVdBLocalCartierEquation
end HigherReconstruction.D5ActualAffine
end
