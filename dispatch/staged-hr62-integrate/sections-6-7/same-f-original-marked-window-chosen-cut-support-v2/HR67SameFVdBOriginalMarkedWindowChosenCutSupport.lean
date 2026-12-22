import HigherReconstruction.HR67SameFVdBOriginalMarkedWindowParameter
import HigherReconstruction.HR67SameFVdBOriginalSelectedWindowCutMarkedPoint
import HigherReconstruction.HR67SameFVdBOriginalOrdinaryCutSupport

/-! The scheme-theoretic reduced cut on the very window selected by
the original marked point is Spec κ with the original arrows. The
ordinary cut has the same singleton support in that window, without
claiming the ordinary scheme is reduced. No regularity of z or
global Cartier divisor is used. -/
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

local instance sameFVdBChosenCutSupportChartRing (U : X.Opens) : CommRing (chartRing U) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op U)))

theorem nativeSameFVdBOriginalMarkedWindow_cut_point_and_ordinary_support :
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
      let V := Spec (nativeSameFVdBLocalReducedChartRing f W)
      let d := Spec.map (CommRingCat.ofHom (nativeSameFReducedClosedFibreFaceRead f U W hW))
      let c := nativeSameFOriginalReducedClosedFibreGluedChartIncl f i
      let xy := Spec.map (CommRingCat.ofHom (nativeSameFReducedClosedFibreQuotient f W))
      ∃ (H : Set.range (nativeSameFVdBLocalReducedLineMap f i W hW e).base ⊆
            Set.range (lineInclude κ false).base)
        (w : V) (z : chartRing W) (m : lineBase κ ⟶ V)
        (E : Spec (CommRingCat.of (NativeSameFReducedClosedFibreChartRing f W ⧸
          nativeSameFCartierWindowReducedCutIdeal f W z)) ≅ lineBase κ),
        let cz := Spec.map (CommRingCat.ofHom (nativeSameFCartierWindowCutToReduced f W z))
        let xz := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nativeSameFCartierWindowCutIdeal W z)))
        nativeSameFReducedClosedFibreQuotient f W z =
          nativeSameFVdBLocalReducedParameter f i W hW e H ∧
        m ≫ (d ≫ c) = ζ ∧ m.base pt = w ∧
        IsPullback m (E.inv ≫ cz) xy xz ∧
        Set.range (Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f W ⊔
            nativeSameFCartierWindowCutIdeal W z)))).base = {xy.base w} := by
  obtain ⟨i, b, H, w, z, hw, _, hz⟩ :=
    nativeSameFVdBOriginalMarkedWindow_parameter f C j hC hj a
  obtain ⟨m, E, hmU, hmw, hread, Hcut⟩ :=
    nativeSameFVdBOriginalWindow_selectedCut_isMarkedPoint f C j hC hj a i b H w z hw hz
  let j₀ := nativeSameFFiniteAffineOldIncl X i
  letI : IsOpenImmersion j₀ := nativeSameFFiniteAffineOldIncl_open X i
  let W := nativeActualChartBasicOpen j₀ b
  let κ := NativeSameFClosedResidueRing R
  letI : Field κ := inferInstanceAs (Field (IsLocalRing.ResidueField R))
  let pt : lineBase κ := IsLocalRing.closedPoint (IsLocalRing.ResidueField R)
  let xy := Spec.map (CommRingCat.ofHom (nativeSameFReducedClosedFibreQuotient f W))
  let qz := Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk (nativeSameFCartierWindowReducedCutIdeal f W z)))
  have hread' : E.hom ≫ m = qz := hread
  have hmw' : m.base pt = w := hmw
  have hred : Set.range (qz ≫ xy).base = {xy.base w} := by
    rw [← hread', Category.assoc]
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      have hv : E.hom.base v = pt :=
        Subsingleton.elim (show PrimeSpectrum κ from E.hom.base v) _
      apply Set.mem_singleton_iff.mpr
      rw [Scheme.comp_base_apply, hv, Scheme.comp_base_apply, hmw']
    · intro hy
      obtain rfl : y = xy.base w := Set.mem_singleton_iff.mp hy
      obtain ⟨v, hv⟩ := E.hom.homeomorph.surjective pt
      change E.hom.base v = pt at hv
      refine ⟨v, ?_⟩
      rw [Scheme.comp_base_apply, hv, Scheme.comp_base_apply, hmw']
  exact ⟨i, b, H, w, z, m, E, hz, hmU, hmw, Hcut,
    (nativeSameFCartierWindow_ordinaryCut_support_eq_reduced f W z).trans hred⟩

#print axioms nativeSameFVdBOriginalMarkedWindow_cut_point_and_ordinary_support
end HigherReconstruction.D5ActualAffine
end
