import HigherReconstruction.DiagonalBRTVFixedRouteSupportedHZeroMarkedRead31

/-! The supported square is obtained from a map read before the last
functor. The ambient image Hom is handled entirely with abstract labels. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Slice
open CategoryTheory
universe u v w s t a b c d
variable {k : Type u} [Field k] (C : Category.{u,v,w} k) (P : C.Obj → Prop)
variable {B : Type s} [CategoryTheory.Category.{t} B]
variable {D : Type a} [CategoryTheory.Category.{b} D]
variable {E : Type c} [CategoryTheory.Category.{d} E]
variable {F : B ⥤ Table.OriginalHZeroObj31 (cut C P).dg}
variable {X Y : B} {T U : Table.OriginalHZeroObj31 (cut C P).dg}
local notation "J" => originalHZeroCutInclusion31 C P

theorem originalHZeroCut_markedForwardSquare_of_after31 (J₀ : B ⥤ D) (E₀ : D ⥤ E)
    (H : E ⥤ Table.OriginalHZeroObj31 C.dg) (η : (F ⋙ (J)) ≅ J₀ ⋙ (E₀ ⋙ H))
    (f : X ⟶ Y) (g : (J₀ ⋙ E₀).obj X ⟶ (J₀ ⋙ E₀).obj Y)
    (read : typedFunctorMapRead31 (J₀ ⋙ E₀) f g)
    (a : H.obj ((J₀ ⋙ E₀).obj X) ≅ (J).obj T)
    (b : H.obj ((J₀ ⋙ E₀).obj Y) ≅ (J).obj U) (j : T ⟶ U)
    (h : H.map (X:=((J₀ ⋙ E₀).obj X)) (Y:=((J₀ ⋙ E₀).obj Y)) g ≫ b.hom =
      a.hom ≫ (J).map j) :
    F.map (X:=X) (Y:=Y) f ≫ (originalHZeroCutLiftIso31 C P ((η.app Y).trans b)).hom =
      (originalHZeroCutLiftIso31 C P ((η.app X).trans a)).hom ≫ j :=
  originalHZeroCut_markedForwardSquare_of_read31 C P (F:=F) (G:=(J₀ ⋙ (E₀ ⋙ H)))
    (X:=X) (Y:=Y) (T:=T) (U:=U) η f a b j
    (H.map (X:=((J₀ ⋙ E₀).obj X)) (Y:=((J₀ ⋙ E₀).obj Y)) g)
    (typedFunctorMapRead_after31 J₀ E₀ H f g read) h

#print axioms originalHZeroCut_markedForwardSquare_of_after31
end HigherReconstruction.PointRecovery.Morita.Slice
end
