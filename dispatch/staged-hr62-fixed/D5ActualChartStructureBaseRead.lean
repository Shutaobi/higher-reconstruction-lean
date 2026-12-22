import D5ActualAtlasFiniteIntersectionRingFace
import D5ActualSectionsEndFaceComposition

/-! The scalar on an original Γ(O)-chart comes from the given X→Spec B.
A checked commutative square over Spec B reads the chart's assigned
coordinate map, rather than declaring some new B-module structure. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A B : CommRingCat.{u}}

def nativeActualStructureBaseHom (p : X ⟶ Spec B) : B →+* chartRing (⊤ : X.Opens) :=
  ((Scheme.ΓSpecIso B).inv ≫ p.appTop).hom

theorem nativeActualChartTopRestriction_reads_appTop
    (j : Spec A ⟶ X) [IsOpenImmersion j] :
    X.presheaf.map (homOfLE (le_top : j.opensRange ≤ ⊤)).op ≫
      (nativeActualOpenTopRingIso j j.opensRange rfl).hom = j.appTop := by
  have h : j.appTop = j.appLE (⊤ : X.Opens) ⊤
      (show (⊤ : (Spec A).Opens) ≤ j ⁻¹ᵁ (⊤ : X.Opens) from le_rfl) :=
    j.app_eq_appLE (U := (⊤ : X.Opens))
  rw [h, nativeActualOpenTopRingIso_hom, Scheme.Hom.map_appLE]

theorem nativeActualChartStructureBase_read
    (p : X ⟶ Spec B) (j : Spec A ⟶ X) [IsOpenImmersion j]
    (α : B ⟶ A) (sq : j ≫ p = Spec.map α) :
    (nativeActualChartRingIso j).hom.hom.comp
      (nativeActualOpenBaseScalar (nativeActualStructureBaseHom p) j.opensRange) = α.hom := by
  let r := X.presheaf.map (homOfLE (le_top : j.opensRange ≤ ⊤)).op
  let topIso := nativeActualOpenTopRingIso j j.opensRange rfl
  have read : r ≫ topIso.hom = j.appTop := nativeActualChartTopRestriction_reads_appTop j
  have e : (((Scheme.ΓSpecIso B).inv ≫ p.appTop) ≫ r) ≫ (nativeActualChartRingIso j).hom = α := by
    calc
      _ = (Scheme.ΓSpecIso B).inv ≫ p.appTop ≫ j.appTop ≫ (Scheme.ΓSpecIso A).hom := by
        change (((Scheme.ΓSpecIso B).inv ≫ p.appTop) ≫ r) ≫
          (topIso ≪≫ Scheme.ΓSpecIso A).hom = _
        simp only [Iso.trans_hom, Category.assoc]
        rw [← Category.assoc r topIso.hom (Scheme.ΓSpecIso A).hom, read]
      _ = (Scheme.ΓSpecIso B).inv ≫ (j ≫ p).appTop ≫ (Scheme.ΓSpecIso A).hom := by
        rw [Scheme.comp_appTop, Category.assoc]
      _ = α := by
        rw [sq, Scheme.ΓSpecIso_naturality, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact congrArg (fun f : B ⟶ A => f.hom) e

#print axioms nativeActualChartTopRestriction_reads_appTop
#print axioms nativeActualChartStructureBase_read
end HigherReconstruction.D5ActualAffine
end
