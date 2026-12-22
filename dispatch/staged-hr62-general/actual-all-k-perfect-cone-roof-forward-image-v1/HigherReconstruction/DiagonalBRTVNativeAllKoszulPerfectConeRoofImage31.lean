import HigherReconstruction.DiagonalBRTVActualKoszulSourceRoofCover31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulPerfectFamilyArrowIso31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawPerfectConeCriterion31

/-! The original derived perfect divisor is covered by the actual strict
roof numerators whose original signed native cone is perfect. This is an
image assertion in the derived category, not an inverse-image criterion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh BoundedQuotient KoszulBounded31
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

def nativeAllKoszulRawConePerfectDivisor31 : MorphismProperty (KoszulBounded31 F) :=
  fun _ _ g => nativeAllKoszulPerfectLabel31 s (nativeKoszulCone31 g)

variable [Fintype I]
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))

include Q₁ a h₁ in
theorem nativeAllKoszulPerfectFamily_has_perfectRoofNumerator31 {X Y : derived31 F}
    (x : X ⟶ Y) (hx : nativeKoszulPerfectConeFamily31 s x) :
    ∃ (U V : KoszulBounded31 F) (g : U ⟶ V),
      nativeAllKoszulRawConePerfectDivisor31 s g ∧
        Nonempty (_root_.CategoryTheory.Arrow.mk ((q31 F).map g) ≅
          _root_.CategoryTheory.Arrow.mk x) := by
  letI : IsNoetherianRing (P k I) := a.regular.noetherian
  obtain ⟨A, rfl⟩ := (nativeKoszulRoofObjs31 F).surjective X
  obtain ⟨B, rfl⟩ := (nativeKoszulRoofObjs31 F).surjective Y
  obtain ⟨U, d, g, hd, _, hr⟩ :=
    nativeKoszul_every_arrow_has_actual_source_roof31 (A:=A) (B:=B) x
  letI : IsIso ((q31 F).map d) := q31_inverts (F:=F) d hd
  let e : _root_.CategoryTheory.Arrow.mk ((q31 F).map g) ≅
      _root_.CategoryTheory.Arrow.mk x :=
    _root_.CategoryTheory.Arrow.isoMk' ((q31 F).map g) x
      (asIso ((q31 F).map d)) (Iso.refl ((q31 F).obj B)) (by
        change (q31 F).map d ≫ x = (q31 F).map g ≫ 𝟙 ((q31 F).obj B)
        simpa only [Category.comp_id] using hr)
  have hg : nativeKoszulPerfectConeFamily31 s ((q31 F).map g) :=
    (nativeKoszulPerfectFamily_arrowIso_iff31 s e).mpr hx
  exact ⟨U, B, g, (nativeAllKoszulPerfectFamily_on_raw31 s Q₁ a h₁ g).mp hg, ⟨e⟩⟩

include Q₁ a h₁ in
theorem nativeAllKoszulPerfectFamily_le_rawConeImage31 :
    nativeKoszulPerfectConeFamily31 s ≤ (nativeAllKoszulRawConePerfectDivisor31 s).map (q31 F) := by
  intro X Y x hx
  obtain ⟨U, V, g, hg, ⟨e⟩⟩ :=
    nativeAllKoszulPerfectFamily_has_perfectRoofNumerator31 s Q₁ a h₁ x hx
  let W := nativeAllKoszulRawConePerfectDivisor31 s
  letI : (W.map (q31 F)).RespectsIso := MorphismProperty.map_respectsIso W (q31 F)
  exact ((W.map (q31 F)).arrow_mk_iso_iff e).mp (W.map_mem_map (q31 F) g hg)

#print axioms nativeAllKoszulRawConePerfectDivisor31
#print axioms nativeAllKoszulPerfectFamily_has_perfectRoofNumerator31
#print axioms nativeAllKoszulPerfectFamily_le_rawConeImage31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
