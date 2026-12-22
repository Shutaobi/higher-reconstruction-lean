import HigherReconstruction.HR67SameFVdBOriginalReducedFibreLeftOrigin
import HigherReconstruction.HR67SameFVdBOriginalPrincipalWindow
import HigherReconstruction.HR67SameFVdBOriginalLocalCartierEquation

/-! Choose a window for the original marked residue point, using its
checked left-range and the existing actual reduced principal-window
construction. On this very window lift the pulled-back left parameter
through the original radical quotient. This constructs the read
q_W(z)=p^*(t) and identifies p(w) with the original affine origin.
Neither regularity of z nor a global Cartier divisor is claimed here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (C : Scheme.{u}) (j : C ⟶ nativeSameFOriginalClosedFibre f)
  (hC : nativeSameFReducedTestOpenSections C)
  (hj : ∀ {Y : Scheme.{u}}, nativeSameFReducedTestOpenSections Y →
    ∀ g : Y ⟶ nativeSameFOriginalClosedFibre f, ∃! m : Y ⟶ C, m ≫ j = g)
  (a : C ≅ markedP1 (NativeSameFClosedResidueRing R))

local instance sameFMarkedParameterChartRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

theorem nativeSameFVdBOriginalMarkedWindow_parameter :
    let κ := NativeSameFClosedResidueRing R
    let pt : lineBase κ := IsLocalRing.closedPoint (IsLocalRing.ResidueField R)
    let ζ := nativeSameFVdBOriginalReducedFibreLeftOriginMap f C j hC hj a
    let e := nativeSameFOriginalReducedClosedFibreGluedProjectiveLineIso f C j hC hj a
    ∃ (i : Fin (nativeSameFFiniteAffineSize X)) (b : nativeSameFFiniteAffineRing X i),
      let j₀ := nativeSameFFiniteAffineOldIncl X i
      letI : IsOpenImmersion j₀ := nativeSameFFiniteAffineOldIncl_open X i
      let U := nativeSameFFiniteAffineOpen X i
      let W := nativeActualChartBasicOpen j₀ b
      let hW : W ≤ U := nativeActualChartBasicOpen_le j₀ b
      let d := Spec.map (CommRingCat.ofHom (nativeSameFReducedClosedFibreFaceRead f U W hW))
      let c := nativeSameFOriginalReducedClosedFibreGluedChartIncl f i
      ∃ (H : Set.range (nativeSameFVdBLocalReducedLineMap f i W hW e).base ⊆
          Set.range (lineInclude κ false).base),
        ∃ (w : Spec (nativeSameFVdBLocalReducedChartRing f W)) (z : chartRing W),
          (d ≫ c).base w = ζ.base pt ∧
          (nativeSameFVdBLocalLineProjection f i W hW e H).base w =
            (nativeSameFMarkedP1LeftOriginAffineMap κ).base pt ∧
          nativeSameFReducedClosedFibreQuotient f W z =
            nativeSameFVdBLocalReducedParameter f i W hW e H := by
  let κ := NativeSameFClosedResidueRing R
  let pt : lineBase κ := IsLocalRing.closedPoint (IsLocalRing.ResidueField R)
  let ζ := nativeSameFVdBOriginalReducedFibreLeftOriginMap f C j hC hj a
  let e := nativeSameFOriginalReducedClosedFibreGluedProjectiveLineIso f C j hC hj a
  let L := lineInclude κ false
  letI : IsOpenImmersion L := lineInclude_isOpen κ false
  have hleft : e.hom.base (ζ.base pt) ∈ Set.range L.base :=
    nativeSameFVdBOriginalReducedFibreLeftOriginMap_left_range f C j hC hj a pt
  obtain ⟨i, b, w, hw, hsub⟩ :=
    nativeSameFVdBOriginalPrincipalWindow_at f e (ζ.base pt) hleft
  let j₀ := nativeSameFFiniteAffineOldIncl X i
  letI : IsOpenImmersion j₀ := nativeSameFFiniteAffineOldIncl_open X i
  let U := nativeSameFFiniteAffineOpen X i
  let W := nativeActualChartBasicOpen j₀ b
  let hW : W ≤ U := nativeActualChartBasicOpen_le j₀ b
  let V := Spec (nativeSameFVdBLocalReducedChartRing f W)
  let d := Spec.map (CommRingCat.ofHom (nativeSameFReducedClosedFibreFaceRead f U W hW))
  let c := nativeSameFOriginalReducedClosedFibreGluedChartIncl f i
  have hw₀ : (d ≫ c).base w = ζ.base pt := hw
  have H : Set.range (nativeSameFVdBLocalReducedLineMap f i W hW e).base ⊆ Set.range L.base := hsub
  let p := nativeSameFVdBLocalLineProjection f i W hW e H
  let ρ := nativeSameFMarkedP1LeftOriginAffineMap κ
  have hfac : p ≫ L = d ≫ c ≫ e.hom :=
    nativeSameFVdBLocalLineProjection_comp f i W hW e H
  have hfac' : p ≫ L = (d ≫ c) ≫ e.hom :=
    hfac.trans (Category.assoc d c e.hom).symm
  have hmarked : ζ ≫ e.hom = ρ ≫ L :=
    nativeSameFVdBOriginalReducedFibreLeftOriginMap_marked f C j hC hj a
  have hpw : p.base w = ρ.base pt := by
    apply L.isOpenEmbedding.injective
    calc
      L.base (p.base w) = (p ≫ L).base w := by rw [Scheme.comp_base_apply]
      _ = ((d ≫ c) ≫ e.hom).base w :=
        congrArg (fun m : V ⟶ markedP1 κ => m.base w) hfac'
      _ = e.hom.base (ζ.base pt) := by rw [Scheme.comp_base_apply, hw₀]
      _ = (ζ ≫ e.hom).base pt := by rw [Scheme.comp_base_apply]
      _ = (ρ ≫ L).base pt := congrArg (fun m : lineBase κ ⟶ markedP1 κ => m.base pt) hmarked
      _ = L.base (ρ.base pt) := by rw [Scheme.comp_base_apply]
  let q := nativeSameFReducedClosedFibreQuotient f W
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  obtain ⟨z, hz⟩ := hq (nativeSameFVdBLocalReducedParameter f i W hW e H)
  exact ⟨i, b, H, w, z, hw₀, hpw, hz⟩

#print axioms nativeSameFVdBOriginalMarkedWindow_parameter
end HigherReconstruction.D5ActualAffine
end
