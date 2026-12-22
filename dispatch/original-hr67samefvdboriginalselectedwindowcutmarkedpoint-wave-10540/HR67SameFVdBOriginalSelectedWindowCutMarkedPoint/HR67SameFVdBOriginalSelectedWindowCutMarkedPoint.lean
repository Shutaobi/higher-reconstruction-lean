import HigherReconstruction.HR67SameFVdBOriginalCartierWindowReducedCut
import HigherReconstruction.HR67SameFVdBOriginalMarkedPointBasicWindowLift
import HigherReconstruction.HR67SameFVdBOriginalMarkedWindowOriginCartesian

/-! The already selected equation and marked point on the same
original basic window give the literal reduced-fibre intersection.
The point lift is the checked lift of the original κ-point;
the two comparisons retain the actual window projection and the
original diagram with the upstairs cut. No regularity of z or
global Cartier choice is assumed. -/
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

local instance sameFVdBPointCutChartRing (U : X.Opens) : CommRing (chartRing U) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op U)))

theorem nativeSameFVdBOriginalWindow_selectedCut_isMarkedPoint
    (i : Fin (nativeSameFFiniteAffineSize X)) (b : nativeSameFFiniteAffineRing X i) :
    let κ := NativeSameFClosedResidueRing R
    let pt : lineBase κ := IsLocalRing.closedPoint (IsLocalRing.ResidueField R)
    let ζ := nativeSameFVdBOriginalReducedFibreLeftOriginMap f C j hC hj a
    let e := nativeSameFOriginalReducedClosedFibreGluedProjectiveLineIso f C j hC hj a
    let j₀ := nativeSameFFiniteAffineOldIncl X i
    letI : IsOpenImmersion j₀ := nativeSameFFiniteAffineOldIncl_open X i
    let U := nativeSameFFiniteAffineOpen X i
    let W := nativeActualChartBasicOpen j₀ b
    let hW : W ≤ U := nativeActualChartBasicOpen_le j₀ b
    let V := Spec (nativeSameFVdBLocalReducedChartRing f W)
    let d := Spec.map (CommRingCat.ofHom (nativeSameFReducedClosedFibreFaceRead f U W hW))
    let c := nativeSameFOriginalReducedClosedFibreGluedChartIncl f i
    ∀ (H : Set.range (nativeSameFVdBLocalReducedLineMap f i W hW e).base ⊆
           Set.range (lineInclude κ false).base)
      (w : V) (z : chartRing W),
      (d ≫ c).base w = ζ.base pt →
      nativeSameFReducedClosedFibreQuotient f W z =
        nativeSameFVdBLocalReducedParameter f i W hW e H →
      let qz := Ideal.Quotient.mk (nativeSameFCartierWindowReducedCutIdeal f W z)
      let cz := Spec.map (CommRingCat.ofHom (nativeSameFCartierWindowCutToReduced f W z))
      let xy := Spec.map (CommRingCat.ofHom (nativeSameFReducedClosedFibreQuotient f W))
      let xz := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nativeSameFCartierWindowCutIdeal W z)))
      ∃ (m : lineBase κ ⟶ V) (E : Spec (CommRingCat.of
          (NativeSameFReducedClosedFibreChartRing f W ⧸
            nativeSameFCartierWindowReducedCutIdeal f W z)) ≅ lineBase κ),
        m ≫ (d ≫ c) = ζ ∧ m.base pt = w ∧
        E.hom ≫ m = Spec.map (CommRingCat.ofHom qz) ∧
        IsPullback m (E.inv ≫ cz) xy xz := by
  dsimp only
  intro H w z hw hz
  let κ := NativeSameFClosedResidueRing R
  let K := lineBase κ
  let pt : K := IsLocalRing.closedPoint (IsLocalRing.ResidueField R)
  let ζ := nativeSameFVdBOriginalReducedFibreLeftOriginMap f C j hC hj a
  let e := nativeSameFOriginalReducedClosedFibreGluedProjectiveLineIso f C j hC hj a
  let j₀ := nativeSameFFiniteAffineOldIncl X i
  letI : IsOpenImmersion j₀ := nativeSameFFiniteAffineOldIncl_open X i
  let U := nativeSameFFiniteAffineOpen X i
  let W := nativeActualChartBasicOpen j₀ b
  let hW : W ≤ U := nativeActualChartBasicOpen_le j₀ b
  let B₀ := NativeSameFReducedClosedFibreChartRing f U
  let B := NativeSameFReducedClosedFibreChartRing f W
  let V := Spec (nativeSameFVdBLocalReducedChartRing f W)
  let dQ : B₀ →+* B := nativeSameFReducedClosedFibreFaceRead f U W hW
  let d := Spec.map (CommRingCat.ofHom dQ)
  let c := nativeSameFOriginalReducedClosedFibreGluedChartIncl f i
  let u := d ≫ c
  letI : Algebra B₀ B := dQ.toAlgebra
  let s : B₀ := nativeSameFReducedClosedFibreQuotient f U ((nativeActualChartRingIso j₀).inv b)
  letI : IsLocalization.Away s B := nativeSameFFiniteReducedClosedFibreBasicOpen_localizes f i b
  letI : IsOpenImmersion d := IsOpenImmersion.of_isLocalization (S := B) s
  letI : IsOpenImmersion c := nativeSameFOriginalReducedClosedFibreGluedChartIncl_open f i
  letI : IsOpenImmersion u := inferInstanceAs (IsOpenImmersion (d ≫ c))
  let p := nativeSameFVdBLocalLineProjection f i W hW e H
  let L := lineInclude κ false
  let ρ := nativeSameFMarkedP1LeftOriginAffineMap κ
  letI : IsOpenImmersion L := lineInclude_isOpen κ false
  obtain ⟨m, hmC⟩ := nativeSameFVdBOriginalMarkedPoint_onBasicWindow f C j hC hj a i b w hw
  have hmC' : IsPullback (𝟙 K) m ζ u := hmC
  have hmU : m ≫ u = ζ := hmC'.w.symm.trans (Category.id_comp _)
  have hmw : m.base pt = w := by
    apply u.isOpenEmbedding.injective
    rw [← Scheme.comp_base_apply, hmU]
    exact hw.symm
  have hfac : p ≫ L = u ≫ e.hom :=
    (nativeSameFVdBLocalLineProjection_comp f i W hW e H).trans
      (Category.assoc d c e.hom).symm
  have hρ : ρ ≫ L = ζ ≫ e.hom :=
    (nativeSameFVdBOriginalReducedFibreLeftOriginMap_marked f C j hC hj a).symm
  have hm : m ≫ p = ρ := by
    apply (cancel_mono L).mp
    rw [Category.assoc, hfac, ← Category.assoc, hmU, hρ]
  letI : IsOpenImmersion (p ≫ L) := by
    rw [hfac]
    infer_instance
  letI : IsOpenImmersion p := IsOpenImmersion.of_comp p L
  have ht : m ≫ p = (𝟙 K) ≫ ρ := hm.trans (Category.id_comp _).symm
  have Hm : IsPullback m (𝟙 K) p ρ := by
    refine ⟨⟨ht⟩, ⟨?_⟩⟩
    refine PullbackCone.IsLimit.mk ht (fun s => s.snd) ?_ ?_ ?_
    · intro s
      apply (cancel_mono p).mp
      rw [Category.assoc, hm]
      exact s.condition.symm
    · intro s
      exact Category.comp_id _
    · intro s g _ hg
      exact (Category.comp_id g).symm.trans hg
  let t : B := nativeSameFVdBLocalReducedParameter f i W hW e H
  have connect (q : B) (hq : q = t) :
      ∃ E : Spec (CommRingCat.of (B ⧸ Ideal.span ({q} : Set B))) ≅ K,
        E.hom ≫ m = Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.mk (Ideal.span ({q} : Set B)))) := by
    subst q
    let Ht := nativeSameFVdBLocalLeftLineOrigin_isPullback f i W hW e H
    exact ⟨Ht.isoIsPullback m (𝟙 K) Hm, Ht.isoIsPullback_hom_fst m (𝟙 K) Hm⟩
  let qz := Ideal.Quotient.mk (nativeSameFCartierWindowReducedCutIdeal f W z)
  let vz := Spec.map (CommRingCat.ofHom qz)
  let cz := Spec.map (CommRingCat.ofHom (nativeSameFCartierWindowCutToReduced f W z))
  let xy := Spec.map (CommRingCat.ofHom (nativeSameFReducedClosedFibreQuotient f W))
  let xz := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nativeSameFCartierWindowCutIdeal W z)))
  obtain ⟨E, hmap⟩ := connect (nativeSameFReducedClosedFibreQuotient f W z) hz
  have hmap' : E.hom ≫ m = vz := hmap
  have HC : IsPullback vz cz xy xz := nativeSameFCartierWindow_reducedCut_isPullback f W z
  have HF : IsPullback m (E.inv ≫ cz) xy xz := by
    refine HC.of_iso E (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simpa only [Iso.refl_hom, Category.comp_id] using hmap'
    · simp only [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  exact ⟨m, E, hmU, hmw, hmap', HF⟩

#print axioms nativeSameFVdBOriginalWindow_selectedCut_isMarkedPoint
end HigherReconstruction.D5ActualAffine
end
