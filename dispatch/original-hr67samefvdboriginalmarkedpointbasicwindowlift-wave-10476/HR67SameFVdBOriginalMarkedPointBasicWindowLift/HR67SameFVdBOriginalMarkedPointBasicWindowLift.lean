import HigherReconstruction.HR67SameFVdBOriginalReducedFibreLeftOrigin
import HigherReconstruction.HR67SameFFiniteReducedClosedFibreBasicOpen
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! The same marked residue point lifts scheme-theoretically through a
genuine reduced basic window of the original affine cover. A single
point on that window is sufficient: Spec κ has one point and the
actual window morphism is open by the original localization read. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (C : Scheme.{u}) (j : C ⟶ nativeSameFOriginalClosedFibre f)
  (hC : nativeSameFReducedTestOpenSections C)
  (hj : ∀ {Y : Scheme.{u}}, nativeSameFReducedTestOpenSections Y →
    ∀ g : Y ⟶ nativeSameFOriginalClosedFibre f, ∃! m : Y ⟶ C, m ≫ j = g)
  (a : C ≅ markedP1 (NativeSameFClosedResidueRing R))

local instance sameFMarkedWindowChartRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

theorem nativeSameFVdBOriginalMarkedPoint_onBasicWindow
    (i : Fin (nativeSameFFiniteAffineSize X)) (b : nativeSameFFiniteAffineRing X i) :
    let j₀ := nativeSameFFiniteAffineOldIncl X i
    letI : IsOpenImmersion j₀ := nativeSameFFiniteAffineOldIncl_open X i
    let U := j₀.opensRange
    let W := nativeActualChartBasicOpen j₀ b
    let hW := nativeActualChartBasicOpen_le j₀ b
    let V := Spec (CommRingCat.of (NativeSameFReducedClosedFibreChartRing f W))
    let d := Spec.map (CommRingCat.ofHom (nativeSameFReducedClosedFibreFaceRead f U W hW))
    let c := nativeSameFOriginalReducedClosedFibreGluedChartIncl f i
    let ζ := nativeSameFVdBOriginalReducedFibreLeftOriginMap f C j hC hj a
    ∀ w : V, (d ≫ c).base w = ζ.base (IsLocalRing.closedPoint (NativeSameFClosedResidueRing R)) →
      ∃ m : lineBase (NativeSameFClosedResidueRing R) ⟶ V,
        IsPullback (𝟙 (lineBase (NativeSameFClosedResidueRing R))) m ζ (d ≫ c) := by
  dsimp only
  intro w hw
  let j₀ := nativeSameFFiniteAffineOldIncl X i
  letI : IsOpenImmersion j₀ := nativeSameFFiniteAffineOldIncl_open X i
  let U := j₀.opensRange
  let W := nativeActualChartBasicOpen j₀ b
  let hW : W ≤ U := nativeActualChartBasicOpen_le j₀ b
  let B := NativeSameFReducedClosedFibreChartRing f U
  let D := NativeSameFReducedClosedFibreChartRing f W
  let r : B →+* D := nativeSameFReducedClosedFibreFaceRead f U W hW
  let d := Spec.map (CommRingCat.ofHom r)
  let c := nativeSameFOriginalReducedClosedFibreGluedChartIncl f i
  let u := d ≫ c
  let κ := NativeSameFClosedResidueRing R
  letI : Field κ := inferInstanceAs (Field (IsLocalRing.ResidueField R))
  let ζ := nativeSameFVdBOriginalReducedFibreLeftOriginMap f C j hC hj a
  letI : Algebra B D := r.toAlgebra
  let s : B := nativeSameFReducedClosedFibreQuotient f U ((nativeActualChartRingIso j₀).inv b)
  letI : IsLocalization.Away s D := nativeSameFFiniteReducedClosedFibreBasicOpen_localizes f i b
  letI : IsOpenImmersion d := IsOpenImmersion.of_isLocalization (S := D) s
  letI : IsOpenImmersion c := nativeSameFOriginalReducedClosedFibreGluedChartIncl_open f i
  letI : IsOpenImmersion u := inferInstanceAs (IsOpenImmersion (d ≫ c))
  have hw' : u.base w = ζ.base (IsLocalRing.closedPoint κ) := hw
  have hRange : Set.range ζ.base ⊆ Set.range u.base := by
    rintro y ⟨v, rfl⟩
    have hv : v = (IsLocalRing.closedPoint κ : PrimeSpectrum κ) :=
      Subsingleton.elim (show PrimeSpectrum κ from v) _
    exact ⟨w, hw'.trans (congrArg ζ.base hv.symm)⟩
  let m := IsOpenImmersion.lift u ζ hRange
  have hm : m ≫ u = ζ := IsOpenImmersion.lift_fac u ζ hRange
  have hs : 𝟙 (lineBase κ) ≫ ζ = m ≫ u := by
    rw [Category.id_comp, hm]
  change ∃ g : lineBase κ ⟶ Spec (CommRingCat.of D), IsPullback (𝟙 (lineBase κ)) g ζ u
  refine ⟨m, ⟨⟨hs⟩, ⟨?_⟩⟩⟩
  refine PullbackCone.IsLimit.mk hs (fun t => t.fst) ?_ ?_ ?_
  · intro t
    exact Category.comp_id _
  · intro t
    apply (cancel_mono u).mp
    rw [Category.assoc, hm]
    exact t.condition
  · intro t g hg _
    exact (Category.comp_id g).symm.trans hg

#print axioms nativeSameFVdBOriginalMarkedPoint_onBasicWindow
end HigherReconstruction.D5ActualAffine
end
