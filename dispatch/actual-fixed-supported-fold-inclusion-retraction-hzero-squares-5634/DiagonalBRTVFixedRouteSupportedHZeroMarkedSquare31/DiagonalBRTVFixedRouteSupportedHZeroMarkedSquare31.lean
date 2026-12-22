import HigherReconstruction.DiagonalBRTVFixedRouteSupportedHZeroIsoLift31
import HigherReconstruction.DiagonalBRTVNatIsoMarkedSquare31

/-! Lift a marked square along the faithful identity-on-Hom inclusion
of a full cut. Its arrows are the ambient ones, not newly selected. -/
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

theorem originalHZeroCut_markedForwardSquare31 (η : (F ⋙ (J)) ≅ G) (f : X ⟶ Y)
    (a : G.obj X ≅ (J).obj T) (b : G.obj Y ≅ (J).obj U) (j : T ⟶ U)
    (h : G.map f ≫ b.hom = a.hom ≫ (J).map j) :
    F.map f ≫ (originalHZeroCutLiftIso31 C P ((η.app Y).trans b)).hom =
      (originalHZeroCutLiftIso31 C P ((η.app X).trans a)).hom ≫ j :=
  natIso_markedForwardSquare31 η f a b ((J).map j) h

#print axioms originalHZeroCut_markedForwardSquare31
end HigherReconstruction.PointRecovery.Morita.Slice
end
