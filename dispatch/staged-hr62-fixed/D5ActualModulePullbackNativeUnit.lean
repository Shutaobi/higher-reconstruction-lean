import D5ActualModulePullbackRingArrow
import D5ActualRelativeSectionUnitUniversal
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous

/-! The native pullback functor of the exact scheme structure arrow,
with its actual additive semilinear section unit in the original
comparison's existing module category. No affine tensor read is asserted. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
attribute [local instance] Types.instFunLike Types.instConcreteCategory
universe u
variable {X Y : Scheme.{u}}

abbrev nativeActualMathlibModulePushforward (g : Y ⟶ X) : Y.Modules ⥤ X.Modules :=
  SheafOfModules.pushforward.{u} (F := Opens.map g.base) (nativeActualModulePullbackRingArrow g)

def nativeActualMathlibModulePullback (g : Y ⟶ X) : X.Modules ⥤ Y.Modules :=
  SheafOfModules.pullback.{u} (F := Opens.map g.base) (nativeActualModulePullbackRingArrow g)

def nativeActualMathlibModulePullbackAdjunction (g : Y ⟶ X) :
    nativeActualMathlibModulePullback g ⊣ nativeActualMathlibModulePushforward g :=
  SheafOfModules.pullbackPushforwardAdjunction.{u}
    (F := Opens.map g.base) (nativeActualModulePullbackRingArrow g)

def nativeActualModulePullbackUnitOfHom (g : Y ⟶ X) (T : X.Modules) (M : Y.Modules)
    (h : T ⟶ (nativeActualMathlibModulePushforward g).obj M) :
    NativeActualRelativeSectionUnit g T M where
  nat := (PresheafOfModules.toPresheaf _).map h.val
  smul_app W r x := by
    let a := (h.val.app (op W)).hom
    change a (r • x) = ((g.app W).hom r) • a x
    exact map_smul a r x

def nativeActualModulePullbackHomOfUnit (g : Y ⟶ X) (T : X.Modules) (M : Y.Modules)
    (η : NativeActualRelativeSectionUnit g T M) :
    T ⟶ (nativeActualMathlibModulePushforward g).obj M := by
  refine ⟨PresheafOfModules.homMk η.nat ?_⟩
  intro W r x
  exact η.smul_app W.unop r x

def nativeActualModulePullbackUnitHomEquiv (g : Y ⟶ X) (T : X.Modules) (M : Y.Modules) :
    (T ⟶ (nativeActualMathlibModulePushforward g).obj M) ≃ NativeActualRelativeSectionUnit g T M where
  toFun := nativeActualModulePullbackUnitOfHom g T M
  invFun := nativeActualModulePullbackHomOfUnit g T M
  left_inv h := by
    apply SheafOfModules.hom_ext
    ext W x
    rfl
  right_inv η := by
    apply NativeActualRelativeSectionUnit.eq_of_nat
    ext W x
    rfl

def nativeActualMathlibModulePullbackUnit (g : Y ⟶ X) (T : X.Modules) :
    NativeActualRelativeSectionUnit g T ((nativeActualMathlibModulePullback g).obj T) :=
  nativeActualModulePullbackUnitOfHom g T _
    ((nativeActualMathlibModulePullbackAdjunction g).unit.app T)

#print axioms nativeActualMathlibModulePullback
#print axioms nativeActualMathlibModulePullbackAdjunction
#print axioms nativeActualModulePullbackUnitHomEquiv
#print axioms nativeActualMathlibModulePullbackUnit
end HigherReconstruction.D5ActualAffine
end
