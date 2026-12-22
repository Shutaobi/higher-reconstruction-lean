import HigherReconstruction.DiagonalBRTVFixedRouteSupportedHZeroMarkedSquare31
import HigherReconstruction.DiagonalBRTVTypedFunctorMapRead31

/-! Apply the exact marked square after a typed arrow read, without
re-elaborating its concrete target Hom as a new equality. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Slice
open CategoryTheory
universe u v w s t
variable {k : Type u} [Field k] (C : Category.{u,v,w} k) (P : C.Obj → Prop)
variable {B : Type s} [CategoryTheory.Category.{t} B]
variable {F : B ⥤ Table.OriginalHZeroObj31 (cut C P).dg}
variable {G : B ⥤ Table.OriginalHZeroObj31 C.dg}
variable {X Y : B} {T U : Table.OriginalHZeroObj31 (cut C P).dg}
local notation "J" => originalHZeroCutInclusion31 C P

theorem originalHZeroCut_markedForwardSquare_of_read31 (η : (F ⋙ (J)) ≅ G) (f : X ⟶ Y)
    (a : G.obj X ≅ (J).obj T) (b : G.obj Y ≅ (J).obj U) (j : T ⟶ U)
    (g : G.obj X ⟶ G.obj Y) (read : typedFunctorMapRead31 G f g)
    (h : g ≫ b.hom = a.hom ≫ (J).map j) :
    F.map (X:=X) (Y:=Y) f ≫ (originalHZeroCutLiftIso31 C P ((η.app Y).trans b)).hom =
      (originalHZeroCutLiftIso31 C P ((η.app X).trans a)).hom ≫ j :=
  originalHZeroCut_markedForwardSquare31 C P η f a b j
    ((congrArg (fun q : G.obj X ⟶ G.obj Y => q ≫ b.hom)
      (show G.map (X:=X) (Y:=Y) f = g from read)).trans h)

#print axioms originalHZeroCut_markedForwardSquare_of_read31
end HigherReconstruction.PointRecovery.Morita.Slice
end
