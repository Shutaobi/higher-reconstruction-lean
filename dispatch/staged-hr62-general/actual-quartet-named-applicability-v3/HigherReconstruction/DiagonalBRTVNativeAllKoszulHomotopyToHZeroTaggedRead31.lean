import HigherReconstruction.DiagonalBRTVNativeAllKoszulRawHomotopyFunctors31

/-! Ordinary arrow readback through the exact object equalities of the
same quotient lift. The transport is solely from the verified factor. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u v a b
variable {C : Type u} {D : Type v} [CategoryTheory.Category.{a} C] [CategoryTheory.Category.{b} D]

theorem mapOfFunctorEq_transport31 {J J' : C ⥤ D} (e : J = J')
    {A B : C} (f : A ⟶ B) :
    eqToHom (congrArg (fun G : C ⥤ D => G.obj A) e).symm ≫
      J.map f ≫ eqToHom (congrArg (fun G : C ⥤ D => G.obj B) e) = J'.map f := by
  cases e
  simp

#print axioms mapOfFunctorEq_transport31
end HigherReconstruction.PointRecovery.Morita.Table

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] (F : P k I)

theorem nativeAllKoszulHomotopyToHZero_taggedRead31
    {A B : KoszulBounded31 F} (f : A ⟶ B) :
    eqToHom (nativeAllKoszulHomotopyToHZero_obj31 F A).symm ≫
      (nativeAllKoszulHomotopyToHZero31 F).map ((nativeKoszulHomotopyProjection31 F).map f) ≫
      eqToHom (nativeAllKoszulHomotopyToHZero_obj31 F B) =
        nativeAllKoszulRawMapAt31 (A:=A) (B:=B) f :=
  Table.mapOfFunctorEq_transport31 (nativeAllKoszulHomotopyToHZero_fac31 F) f

#print axioms nativeAllKoszulHomotopyToHZero_taggedRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
