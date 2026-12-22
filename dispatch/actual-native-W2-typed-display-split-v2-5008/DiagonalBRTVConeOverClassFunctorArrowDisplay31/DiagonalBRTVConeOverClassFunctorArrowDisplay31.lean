import HigherReconstruction.DiagonalBRTVConeOverClassArrowIso31

/-! Change a display by an equality of the actual ordinary numerator
functors, then use the represented-cone arrow square. No large
concrete categorical maps are unfolded to compare their Hom types. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u v w d
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {D : Type d} [_root_.CategoryTheory.Category D]

theorem coneOverClass_of_functorArrowDisplay31
    (J J' : D ⥤ OriginalHZeroObj31 L) (e : J = J')
    {X Y : D} (g : X ⟶ Y) {A B Z : S}
    {f : (⟨A⟩ : OriginalHZeroObj31 L) ⟶ ⟨B⟩}
    (a : _root_.CategoryTheory.Arrow.mk (J.map g) ≅ _root_.CategoryTheory.Arrow.mk f)
    (hg : L.ConeOverClass31 (X:=(J'.obj X).val) (Y:=(J'.obj Y).val) (J'.map g) Z) :
    L.ConeOverClass31 (X:=A) (Y:=B) f Z := by
  subst J'
  exact coneOverClass_of_arrowIso31 a hg

#print axioms coneOverClass_of_functorArrowDisplay31
end HigherReconstruction.PointRecovery.Morita.Table
end
