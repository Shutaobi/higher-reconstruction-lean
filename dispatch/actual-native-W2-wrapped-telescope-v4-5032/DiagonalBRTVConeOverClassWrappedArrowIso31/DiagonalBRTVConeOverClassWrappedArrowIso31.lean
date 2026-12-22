import HigherReconstruction.DiagonalBRTVConeOverClassArrowIso31

/-! Represented-cone arrow transport with the literal ordinary
object wrappers still in the telescope. This avoids repeated
elaboration of endpoint equivalences in applications. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}

theorem coneOverClass_of_wrappedArrowIso31
    {A B C D : OriginalHZeroObj31 L} {Z : S}
    {f : A ⟶ B} {g : C ⟶ D}
    (e : _root_.CategoryTheory.Arrow.mk f ≅ _root_.CategoryTheory.Arrow.mk g)
    (hf : L.ConeOverClass31 (X:=A.val) (Y:=B.val) f Z) :
    L.ConeOverClass31 (X:=C.val) (Y:=D.val) g Z := by
  cases A
  cases B
  cases C
  cases D
  exact coneOverClass_of_arrowIso31 e hf

#print axioms coneOverClass_of_wrappedArrowIso31
end HigherReconstruction.PointRecovery.Morita.Table
end
