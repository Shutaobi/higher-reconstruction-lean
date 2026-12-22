import D5ActualChartInvertOwnSection
import D5ActualTautologicalChartBasisCut
import D5ActualTautologicalNaturalFrame
import D5ActualSectionsRestrictionOver

/-! The one chosen actual path determinant is already invertible on its
literal principal image. On every smaller real open it remains a unit
through the true O-section restriction. Hence the same path vectors,
not a newly chosen frame, produce the natural local presentation. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {A : CommRingCat.{u}} {T : X.Modules}
variable {I : Type v} [Fintype I] [DecidableEq I]

theorem nativeActualOwnSectionOpen_unit_below
    (j : Spec A ⟶ X) [IsOpenImmersion j] (a : X.presheaf.obj (op j.opensRange))
    (W : X.Opens) (h : W ≤ nativeActualChartOwnSectionOpen j a) :
    IsUnit (nativeActualOpenRingRestriction j.opensRange W
      (h.trans (nativeActualChartBasicOpen_le j ((nativeActualChartRingIso j).hom a))) a) := by
  let V := nativeActualChartOwnSectionOpen j a
  let hv : V ≤ j.opensRange := nativeActualChartBasicOpen_le j ((nativeActualChartRingIso j).hom a)
  have hU : IsUnit (nativeActualOpenRingRestriction j.opensRange V hv a) :=
    nativeActualChartOwnSectionOpen_unit j a
  change IsUnit (nativeActualOpenRingRestriction j.opensRange W (h.trans hv) a)
  rw [nativeActualOpenRingRestriction_comp_apply j.opensRange V W hv h a]
  exact hU.map (nativeActualOpenRingRestriction V W h)

def nativeActualTautologicalNaturalFrame_on_ownDetOpen
    (j : Spec A ⟶ X) [IsOpenImmersion j] (j₀ : nativeStructureModule X ⟶ T)
    (word : I → (T ⟶ T))
    (old : ∀ (W : X.Opens), W ≤ j.opensRange →
      chartSections W T ≃ₗ[X.presheaf.obj (op W)] (I → X.presheaf.obj (op W)))
    (oldRead : ∀ (W : X.Opens) (h : W ≤ j.opensRange) (x : chartSections j.opensRange T) (i : I),
      old W h (nativeActualSectionsRestriction j.opensRange W h T x) i =
        nativeActualOpenRingRestriction j.opensRange W h (old j.opensRange le_rfl x i)) :
    NativeActualChartFreeRetract T (nativeActualChartOwnSectionOpen j
      (nativeActualTautologicalMatrix j.opensRange j₀ word (old j.opensRange le_rfl)).det) I := by
  let C := nativeActualTautologicalMatrix j.opensRange j₀ word (old j.opensRange le_rfl)
  let V := nativeActualChartOwnSectionOpen j C.det
  let hv : V ≤ j.opensRange :=
    nativeActualChartBasicOpen_le j ((nativeActualChartRingIso j).hom C.det)
  change NativeActualChartFreeRetract T V I
  refine nativeActualTautologicalNaturalFrame j₀ word ?_
  intro W h
  exact nativeActualTautologicalColumns_basis_on_cut j.opensRange W (h.trans hv) j₀ word
    (old j.opensRange le_rfl) (old W (h.trans hv)) (oldRead W (h.trans hv))
    (nativeActualOwnSectionOpen_unit_below j C.det W h)

#print axioms nativeActualOwnSectionOpen_unit_below
#print axioms nativeActualTautologicalNaturalFrame_on_ownDetOpen
end HigherReconstruction.D5ActualAffine
end
