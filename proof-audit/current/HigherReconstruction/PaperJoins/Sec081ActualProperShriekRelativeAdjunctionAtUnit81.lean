import Mathlib.CategoryTheory.Equivalence

/-! The proper upper-shriek structure-object comparison requires
only the actual structure-sheaf components of the independently named
relative adjunction and base-change theorems. Stacks 48.6.2(3), 0AA8,
applies to the proper f, the affine flat adic map qY (finite Tor
dimension zero), and O_Y[0] in D_QCoh^+. There is no assertion of flat
base change of upper shrieks on the whole unbounded category.
Likewise g^! O_S and h^! O_S are the actual bounded-below objects
provided by standard hypersurface/smooth adjunction and transitivity,
not chosen global functors on arbitrary unbounded complexes. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open CategoryTheory
universe b c d e vb vc vd ve
set_option autoImplicit false

/-- Categorical cancellation from only the named structure-object
components. The genuine geometric application supplies the four
actual D_QC models and g^! O_S, h^! O_S as objects in them. -/
def nativeActualProperShriekStructureFromRelativeAdjunctionAtUnit81
    {DY : Type b} {DX : Type c} {DYc : Type d} {DXc : Type e}
    [Category.{vb} DY] [Category.{vc} DX]
    [Category.{vd} DYc] [Category.{ve} DXc]
    (OY : DY) (OX L : DX) (OYc : DYc) (OXc : DXc)
    (gAtOS : DY) (hAtOS : DX)
    (fSharp : DY ⥤ DX) (fcSharp : DYc ⥤ DXc)
    (qY : DY ⥤ DYc) (qX : DX ⥤ DXc)
    (SY : DY ≌ DY) (SX : DX ≌ DX)
    (composition : fSharp.obj gAtOS ≅ hAtOS)
    (hypersurfaceAdjunction : gAtOS ≅ SY.functor.obj OY)
    (smoothAdjunction : hAtOS ≅ SX.functor.obj L)
    (shiftExact : fSharp.obj (SY.functor.obj OY) ≅ SX.functor.obj (fSharp.obj OY))
    (lineTrivial : L ≅ OX)
    (completionBC : qX.obj (fSharp.obj OY) ≅ fcSharp.obj (qY.obj OY))
    (pullYStructure : qY.obj OY ≅ OYc)
    (pullXStructure : qX.obj OX ≅ OXc) :
    fcSharp.obj OYc ≅ OXc := by
  let shifted : SX.functor.obj (fSharp.obj OY) ≅ SX.functor.obj OX :=
    shiftExact.symm ≪≫
      fSharp.mapIso hypersurfaceAdjunction.symm ≪≫
      composition ≪≫ smoothAdjunction ≪≫
      SX.functor.mapIso lineTrivial
  let relative : fSharp.obj OY ≅ OX :=
    SX.unitIso.app (fSharp.obj OY) ≪≫
      SX.inverse.mapIso shifted ≪≫ (SX.unitIso.app OX).symm
  exact fcSharp.mapIso pullYStructure.symm ≪≫
    completionBC.symm ≪≫ qX.mapIso relative ≪≫ pullXStructure

#print axioms nativeActualProperShriekStructureFromRelativeAdjunctionAtUnit81
end HigherReconstruction.D5ActualAffine
end
