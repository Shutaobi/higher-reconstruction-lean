import D5ActualPublishedClosedFibreSameULocalModuleSectionEquiv
import D5ActualChartModulePullbackEndRead

/-! The checked section comparison installs the existing native
chart-pullback record for the literal map from the nonreduced
original κ-fibre to the old scheme and the same old U. It is not a
new global pullback object or a proposed abstract glue. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory Opposite
open GenericDoubleRoot Weyl Singular HROriginalKMIndependentOldRawAtlas
open HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u

private def nativeOriginalKappaChartPullbackFromActualComparison
    {X Y : Scheme.{u}} (g : Y ⟶ X) (W : X.Opens) (V : Y.Opens)
    (T : X.Modules) (T' : Y.Modules) (hV : V = g ⁻¹ᵁ W)
    (data : let R := X.presheaf.obj (op W)
      let B := Y.presheaf.obj (op V)
      letI : Algebra R B := (g.appLE W V hV.le).hom.toAlgebra
      (B ⊗[R] chartSections W T) ≃ₗ[B] chartSections V T') :
    NativeActualChartModulePullback g W T T' := by
  subst V
  let Z := g ⁻¹ᵁ W
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let B : CommRingCat.{u} := Y.presheaf.obj (op Z)
  let a : op Z ⟶ op Z := (homOfLE (le_rfl : Z ≤ Z)).op
  have app : g.appLE W Z le_rfl = g.app W := by
    change g.app W ≫ Y.presheaf.map a = g.app W
    have ha : a = 𝟙 (op Z) := Subsingleton.elim _ _
    rw [ha, Y.presheaf.map_id, Category.comp_id]
  let J : (R →+* B) → Type u := fun f =>
    letI : Algebra R B := f.toAlgebra
    (B ⊗[R] chartSections W T) ≃ₗ[B] chartSections Z T'
  have happ : (g.appLE W Z le_rfl).hom = (g.app W).hom :=
    congrArg (fun f : R ⟶ B => f.hom) app
  have eLE : J (g.appLE W Z le_rfl).hom := data
  letI : Algebra R B := (g.app W).hom.toAlgebra
  letI : Module R (chartSections Z T') := Module.compHom (chartSections Z T') (g.app W).hom
  letI : IsScalarTower R B (chartSections Z T') := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let e : (B ⊗[R] chartSections W T) ≃ₗ[B] chartSections Z T' :=
    cast (congrArg J happ) eLE
  let u : chartSections W T →ₗ[R] chartSections Z T' :=
    (e.toLinearMap.restrictScalars R).comp (TensorProduct.mk R B (chartSections W T) 1)
  exact ⟨u, e, fun _ => rfl⟩

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)
variable (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable (s : Finset (Fin 6)) (hs : s.Nonempty)

def nativeD5OriginalKappaSameULocalOldChartPullback :
    NativeActualChartModulePullback (actualCompletedKappaToIndependentOld K c i hi)
      (actualOldKappaFiniteWindow K (s.image nativeD5SixChartIndex)) U
      (nativeD5OriginalKappaSameULocalModule K U c i hi pt s hs) :=
  let I := s.image nativeD5SixChartIndex
  nativeOriginalKappaChartPullbackFromActualComparison
    (actualCompletedKappaToIndependentOld K c i hi)
    (actualOldKappaFiniteWindow K I) (publishedClosedFibreFiniteOpen K c i hi I) U
    (nativeD5OriginalKappaSameULocalModule K U c i hi pt s hs)
    (actualPublishedKappaFiniteWindow_originalOld K c i hi I)
    (nativeD5OriginalKappaSameULocalModuleSectionEquiv K U c i hi pt s hs).symm

#print axioms nativeD5OriginalKappaSameULocalOldChartPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
