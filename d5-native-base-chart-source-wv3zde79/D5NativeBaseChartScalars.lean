import D5ActualAtlasEval
import HigherReconstruction.D5GeoRegularPair

/-! Restriction of scalars for actual scheme charts over the original completed D₅ base.
The scheme and structure morphism are given; no pullback sheaf is asserted. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {K : Type u} [Field K]

abbrev completedBaseRing (c : K) :=
  HigherReconstruction.D5Contact.Formal.Geometry.Local.BaseRing c

def completedBaseRingObj (c : K) : CommRingCat.{u} :=
  CommRingCat.of (completedBaseRing c)

abbrev completedBaseScheme (c : K) : Scheme.{u} :=
  AlgebraicGeometry.Spec (completedBaseRingObj c)

variable {X : Scheme.{u}}

def chartScalar (c : K) (f : X ⟶ completedBaseScheme c) (U : X.Opens)
    (hU : U ≤ f ⁻¹ᵁ (⊤ : (completedBaseScheme c).Opens)) :
    completedBaseRingObj c ⟶ X.presheaf.obj (op U) :=
  (Scheme.ΓSpecIso (completedBaseRingObj c)).inv ≫ f.appLE ⊤ U hU

theorem chartScalar_natural (c : K) (f : X ⟶ completedBaseScheme c) (U W : X.Opens)
    (h : W ≤ U) (hU : U ≤ f ⁻¹ᵁ (⊤ : (completedBaseScheme c).Opens)) :
    chartScalar c f U hU ≫ X.presheaf.map (homOfLE h).op =
      chartScalar c f W (h.trans hU) := by
  simp only [chartScalar, Category.assoc, Scheme.Hom.appLE_map]

def nativeSectionsOverBase (c : K) (f : X ⟶ completedBaseScheme c) (U : X.Opens)
    (hU : U ≤ f ⁻¹ᵁ (⊤ : (completedBaseScheme c).Opens)) :
    X.Modules ⥤ ModuleCat.{u} (completedBaseRing c) :=
  SheafOfModules.evaluation X.ringCatSheaf (op U) ⋙
    ModuleCat.restrictScalars (chartScalar c f U hU).hom

theorem nativeSectionsOverBase_smul (c : K) (f : X ⟶ completedBaseScheme c) (U : X.Opens)
    (hU : U ≤ f ⁻¹ᵁ (⊤ : (completedBaseScheme c).Opens))
    (T : X.Modules) (r : completedBaseRing c)
    (x : (nativeSectionsOverBase c f U hU).obj T) :
    r • x = (chartScalar c f U hU).hom r • (show chartSections U T from x) :=
  rfl

theorem evalOverBase_apply (c : K) (f : X ⟶ completedBaseScheme c) (U : X.Opens)
    (hU : U ≤ f ⁻¹ᵁ (⊤ : (completedBaseScheme c).Opens))
    (T : X.Modules) (a : T ⟶ T) (x : (nativeSectionsOverBase c f U hU).obj T) :
    (nativeSectionsOverBase c f U hU).map a x = evalLinear U T a x :=
  rfl

#print axioms chartScalar_natural
#print axioms nativeSectionsOverBase_smul
#print axioms evalOverBase_apply

end HigherReconstruction.D5ActualAffine
end
