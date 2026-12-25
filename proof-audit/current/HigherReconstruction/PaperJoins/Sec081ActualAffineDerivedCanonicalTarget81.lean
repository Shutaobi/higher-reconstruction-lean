import HigherReconstruction.PaperJoins.Sec081ActualCentralPoneTestDetectionFromActualQCAffineLinks
import D5ActualRelativeSectionUnitUniversal

/-! Derived affine comparison to the actual chosen ordinary pullback.
The independently chosen ordinary pullback is constructed by the
ordinary universal property; the same-object comparison is a theorem.
The standard degree-zero comparison is taken only for locally free U. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u v w
set_option autoImplicit false

structure NativeActualAffineDerivedOrdinaryRead81 {X Y : Scheme.{u}}
    {D₀ D₁ : Type v} [Category.{w} D₀] [Category.{w} D₁]
    (g : Y ⟶ X)
    (F₀ : NativeActualQCModules X ⥤ D₀) (F₁ : NativeActualQCModules Y ⥤ D₁)
    (S₀ : ℤ → D₀ ⥤ D₀) (S₁ : ℤ → D₁ ⥤ D₁)
    (U : NativeActualQCModules X) where
  pull : D₀ ⥤ D₁
  push : D₁ ⥤ D₀
  adj : pull ⊣ push
  conservative : push.ReflectsIsomorphisms
  shift : ∀ n, S₁ n ⋙ push ≅ push ⋙ S₀ n
  ordinary : NativeActualQCModules Y
  unit : NativeActualRelativeSectionUnit g U.obj ordinary.obj
  unitCanonical : unit.IsCanonicalPullbackUnit
  degreeZero : pull.obj (F₀.obj U) ≅ F₁.obj ordinary

def NativeActualAffineDerivedOrdinaryRead81.atCanonical
    {X Y : Scheme.{u}}
    {D₀ D₁ : Type v} [Category.{w} D₀] [Category.{w} D₁]
    {g : Y ⟶ X}
    {F₀ : NativeActualQCModules X ⥤ D₀} {F₁ : NativeActualQCModules Y ⥤ D₁}
    {S₀ : ℤ → D₀ ⥤ D₀} {S₁ : ℤ → D₁ ⥤ D₁}
    {U : NativeActualQCModules X}
    (P : NativeActualAffineDerivedOrdinaryRead81 g F₀ F₁ S₀ S₁ U)
    (V : NativeActualQCModules Y)
    (η : NativeActualRelativeSectionUnit g U.obj V.obj)
    (hη : η.IsCanonicalPullbackUnit) :
    NativeActualQCAdjacentDerivedData81 g F₀ F₁ S₀ S₁ U V η where
  pull := P.pull
  push := P.push
  adj := P.adj
  conservative := P.conservative
  shift := P.shift
  same := P.degreeZero.trans (F₁.mapIso ((nativeActualAffineQC Y).isoMk
    (NativeActualRelativeSectionUnit.canonicalComparison P.unit η P.unitCanonical hη)))

#print axioms NativeActualAffineDerivedOrdinaryRead81.atCanonical
end HigherReconstruction.D5ActualAffine
end
