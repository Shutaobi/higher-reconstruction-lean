import Mathlib.CategoryTheory.Equivalence

/-! Categorical cancellation of the relative dimension shift and the
actual flat completion comparison for a proper upper shriek. Each iso
in the interface is a standard operation of the genuine derived model:
composition of upper shrieks, smooth and hypersurface adjunction,
exactness under translation, and flat-base-change for the right
adjoint of proper pushforward. The canonical line trivialization is
supplied separately by the native geometry, not as the desired
proper-shriek structure-object assertion. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open CategoryTheory
universe a b c d e va vb vc vd ve
set_option autoImplicit false

/-- All five categories are genuine D_QC reads in the geometric use.
Y is the hypersurface arc target, X its smooth source over S, and
Yc,Xc the actual adic pullback. This is only the categorical construction
of the resulting iso, not a proof of the named standard duality functors. -/
def nativeActualProperShriekStructureFromRelativeAdjunction81
    {DS : Type a} {DY : Type b} {DX : Type c}
    {DYc : Type d} {DXc : Type e}
    [Category.{va} DS] [Category.{vb} DY] [Category.{vc} DX]
    [Category.{vd} DYc] [Category.{ve} DXc]
    (OS : DS) (OY : DY) (OX L : DX) (OYc : DYc) (OXc : DXc)
    (gSharp : DS ⥤ DY) (hSharp : DS ⥤ DX)
    (fSharp : DY ⥤ DX) (fcSharp : DYc ⥤ DXc)
    (qY : DY ⥤ DYc) (qX : DX ⥤ DXc)
    (SY : DY ≌ DY) (SX : DX ≌ DX)
    (composition : gSharp ⋙ fSharp ≅ hSharp)
    (hypersurfaceAdjunction : gSharp.obj OS ≅ SY.functor.obj OY)
    (smoothAdjunction : hSharp.obj OS ≅ SX.functor.obj L)
    (shiftExact : SY.functor ⋙ fSharp ≅ fSharp ⋙ SX.functor)
    (lineTrivial : L ≅ OX)
    (completionBC : fSharp ⋙ qX ≅ qY ⋙ fcSharp)
    (pullYStructure : qY.obj OY ≅ OYc)
    (pullXStructure : qX.obj OX ≅ OXc) :
    fcSharp.obj OYc ≅ OXc := by
  let shifted : SX.functor.obj (fSharp.obj OY) ≅ SX.functor.obj OX :=
    (shiftExact.app OY).symm ≪≫
      fSharp.mapIso hypersurfaceAdjunction.symm ≪≫
      composition.app OS ≪≫ smoothAdjunction ≪≫
      SX.functor.mapIso lineTrivial
  let relative : fSharp.obj OY ≅ OX :=
    SX.unitIso.app (fSharp.obj OY) ≪≫
      SX.inverse.mapIso shifted ≪≫ (SX.unitIso.app OX).symm
  exact fcSharp.mapIso pullYStructure.symm ≪≫
    (completionBC.app OY).symm ≪≫ qX.mapIso relative ≪≫ pullXStructure

#print axioms nativeActualProperShriekStructureFromRelativeAdjunction81
end HigherReconstruction.D5ActualAffine
end
