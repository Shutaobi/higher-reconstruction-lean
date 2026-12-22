import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.CommSq
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! The native preservation step used in Stacks [01EP].  The underlying
presheaf of an injective sheaf of modules on the same scheme is injective:
module sheafification is a left adjoint and preserves pullbacks. This does
not select an injective presentation or assert Čech acyclicity. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u u₁ u₂ v₁ v₂

private theorem nativePreservesMonomorphismsOfPreservesPullbacks
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F] :
    F.PreservesMonomorphisms where
  preserves {A B} f hf := by
    letI : Mono f := hf
    have h : IsPullback (𝟙 A) (𝟙 A) f f :=
      IsPullback.of_horiz_isIso_mono ⟨rfl⟩
    have hF : IsPullback (F.map (𝟙 A)) (F.map (𝟙 A)) (F.map f) (F.map f) :=
      F.map_isPullback h
    exact ⟨fun g k e => (hF.lift_fst g k e).symm.trans (hF.lift_snd g k e)⟩

attribute [local instance] Types.instFunLike Types.instConcreteCategory in
theorem nativeActualModuleInjective_presheaf
    {X : Scheme.{u}} (I : X.Modules) (hI : Injective I) : Injective I.val := by
  letI : (PresheafOfModules.sheafification.{u} (𝟙 X.ringCatSheaf.val)).PreservesMonomorphisms :=
    nativePreservesMonomorphismsOfPreservesPullbacks _
  exact (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 X.ringCatSheaf.val)).map_injective I hI

#print axioms nativeActualModuleInjective_presheaf
end HigherReconstruction.D5ActualAffine
end
