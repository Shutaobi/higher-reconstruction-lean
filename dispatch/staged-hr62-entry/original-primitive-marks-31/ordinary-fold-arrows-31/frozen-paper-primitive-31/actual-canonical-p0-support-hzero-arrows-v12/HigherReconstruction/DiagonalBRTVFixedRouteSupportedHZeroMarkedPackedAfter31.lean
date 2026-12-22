import HigherReconstruction.DiagonalBRTVFixedRouteSupportedHZeroMarkedAfter31

/-! Keep the known ambient square typed at its literal input labels.
Clients compare the pre-last-functor data, not the post-functor
composite equation at their much larger concrete target labels. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe u v w s t a b c d
variable {D : Type a} [CategoryTheory.Category.{b} D]
variable {E : Type c} [CategoryTheory.Category.{d} E]

structure TypedFunctorMarkedSquare31 (H : D ⥤ E) {X Y : D} (g : X ⟶ Y)
    {P Q : E} (a : H.obj X ≅ P) (b : H.obj Y ≅ Q) (j : P ⟶ Q) : Prop where
  comm : H.map (X:=X) (Y:=Y) g ≫ b.hom = a.hom ≫ j

theorem typedFunctorMarkedSquare_of_read31 (H : D ⥤ E) {X Y : D} (g : X ⟶ Y)
    {P Q : E} (a : H.obj X ≅ P) (b : H.obj Y ≅ Q) (j : P ⟶ Q)
    (m : H.obj X ⟶ H.obj Y) (read : typedFunctorMapRead31 H g m)
    (h : m ≫ b.hom = a.hom ≫ j) : TypedFunctorMarkedSquare31 H g a b j :=
  ⟨(congrArg (fun v : H.obj X ⟶ H.obj Y => v ≫ b.hom)
    (show H.map (X:=X) (Y:=Y) g = m from read)).trans h⟩

namespace Slice
variable {k : Type u} [Field k] (C : Category.{u,v,w} k) (P : C.Obj → Prop)
variable {B : Type s} [CategoryTheory.Category.{t} B]
variable {F : B ⥤ Table.OriginalHZeroObj31 (cut C P).dg}
variable {X Y : B} {T U : Table.OriginalHZeroObj31 (cut C P).dg}
local notation "J" => originalHZeroCutInclusion31 C P

theorem originalHZeroCut_markedForwardSquare_of_packedAfter31
    (J₀ : B ⥤ D) (E₀ : D ⥤ E) (H : E ⥤ Table.OriginalHZeroObj31 C.dg)
    (η : (F ⋙ (J)) ≅ J₀ ⋙ (E₀ ⋙ H))
    (f : X ⟶ Y) (g : (J₀ ⋙ E₀).obj X ⟶ (J₀ ⋙ E₀).obj Y)
    (read : typedFunctorMapRead31 (J₀ ⋙ E₀) f g)
    (a : H.obj ((J₀ ⋙ E₀).obj X) ≅ (J).obj T)
    (b : H.obj ((J₀ ⋙ E₀).obj Y) ≅ (J).obj U) (j : T ⟶ U)
    (h : TypedFunctorMarkedSquare31 H (X:=((J₀ ⋙ E₀).obj X)) (Y:=((J₀ ⋙ E₀).obj Y))
      g a b ((J).map (X:=T) (Y:=U) j)) :
    F.map (X:=X) (Y:=Y) f ≫ (originalHZeroCutLiftIso31 C P ((η.app Y).trans b)).hom =
      (originalHZeroCutLiftIso31 C P ((η.app X).trans a)).hom ≫ j :=
  originalHZeroCut_markedForwardSquare_of_after31 C P (F:=F)
    (X:=X) (Y:=Y) (T:=T) (U:=U) J₀ E₀ H η f g read a b j h.comm

end Slice
#print axioms typedFunctorMarkedSquare_of_read31
#print axioms Slice.originalHZeroCut_markedForwardSquare_of_packedAfter31
end HigherReconstruction.PointRecovery.Morita
end
