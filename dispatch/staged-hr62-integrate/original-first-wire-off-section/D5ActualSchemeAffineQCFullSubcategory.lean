import D5ActualPointwiseSectionsOnChartPrincipal
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! The affine-principal-open criterion for quasi-coherence on actual
scheme module sheaves. The actual local splitting hypotheses give this
criterion on *every* affine chart and *every* principal subopen. This
does not construct derived categories or identify their degree-zero functor. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u v

def nativeActualAffineQC (X : Scheme.{u}) : ObjectProperty X.Modules :=
  fun T => ∀ {A : CommRingCat.{u}} (j : Spec A ⟶ X) [IsOpenImmersion j] (a : A),
    NativeActualModuleLocalizes j.opensRange (nativeActualChartBasicOpen j a)
      (nativeActualChartBasicOpen_le j a) T
      (Submonoid.powers ((nativeActualChartRingIso j).inv a))

abbrev NativeActualQCModules (X : Scheme.{u}) := (nativeActualAffineQC X).FullSubcategory

theorem nativeActualPointwiseSplit_top_of_cover
    {X : Scheme.{u}} {I : Type v} {T : X.Modules} (U : I → X.Opens)
    (cover : (⨆ a, U a) = ⊤) (point : ∀ a, NativeActualTPointwiseSplit T (U a)) :
    NativeActualTPointwiseSplit T ⊤ := by
  intro x hx
  have hc : x ∈ (⨆ a, U a) := by rw [cover]; exact hx
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hc
  obtain ⟨V, _, hxV, n, P⟩ := point a x ha
  exact ⟨V, le_top, hxV, n, P⟩

theorem nativeActualAffineQC_of_pointwiseSplit {X : Scheme.{u}} {T : X.Modules}
    (point : NativeActualTPointwiseSplit T ⊤) : nativeActualAffineQC X T := by
  intro A j hj a
  let κ : ∀ k : Unit, Spec ((fun _ : Unit => A) k) ⟶ X := fun _ => j
  letI : ∀ k, IsOpenImmersion (κ k) := fun _ => hj
  exact nativeActualAtlasBasic_modLocalizes_of_pointwise κ
    (fun _ => point.onSubopen le_top) (⟨(), a⟩ : Σ _ : Unit, A)

def nativeActualQCModule_of_pointwiseCover
    {X : Scheme.{u}} {I : Type v} (T : X.Modules) (U : I → X.Opens)
    (cover : (⨆ a, U a) = ⊤) (point : ∀ a, NativeActualTPointwiseSplit T (U a)) :
    NativeActualQCModules X :=
  ⟨T, nativeActualAffineQC_of_pointwiseSplit (nativeActualPointwiseSplit_top_of_cover U cover point)⟩

theorem nativeActualQCModule_of_pointwiseCover_obj
    {X : Scheme.{u}} {I : Type v} (T : X.Modules) (U : I → X.Opens)
    (cover : (⨆ a, U a) = ⊤) (point : ∀ a, NativeActualTPointwiseSplit T (U a)) :
    (nativeActualQCModule_of_pointwiseCover T U cover point).obj = T := rfl

#print axioms nativeActualPointwiseSplit_top_of_cover
#print axioms nativeActualAffineQC_of_pointwiseSplit
#print axioms nativeActualQCModule_of_pointwiseCover_obj
end HigherReconstruction.D5ActualAffine
end
