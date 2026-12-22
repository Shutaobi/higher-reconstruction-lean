import HigherReconstruction.DiagonalBRTVOriginalTableHZeroSquareOfClosed31
import HigherReconstruction.DiagonalBRTVOriginalTableClosedZeroCategoryGlue31
import HigherReconstruction.DiagonalBRTVActualSYLiteralCokerTypedSquares31

/-! Pass a closed square to H⁰, and read naturality of a natural
isomorphism into a strict representative functor composed with an
actual chain readback. These statements are typed at abstract carriers
before any formal power-series matrix categories are substituted. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory DiagonalClasses
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31 (actualArrowSquare31)
universe u v w t c z
variable {k : Type u} [Field k] {X : Type w}

theorem originalHZero_arrowSquare_of_zcomp31 (L : Table.{u,v,w} k X)
    {A B C D : X} (f : L.ZMap A B 0) (g : L.ZMap C D 0)
    (i : L.ZMap A C 0) (j : L.ZMap B D 0)
    (h : L.zcomp (zero_add (0:ℤ)) j f = L.zcomp (zero_add (0:ℤ)) g i) :
    actualArrowSquare31 (D:=OriginalHZeroObj31 L) (degreeZero f)
      (degreeZero i) (degreeZero j) (degreeZero g) :=
  originalHZero_square_of_zcomp31 L f g i j h

variable {Y : Type t} {C : Type c} [CategoryTheory.Category.{z} C]

theorem originalStrictHZeroReadbackNatIso_square31
    (L : Table.{u,v,w} k X) {M : Table.{u,v,t} k Y}
    (obj : C → X) (Z : ∀ {A B : C}, (A ⟶ B) → L.ZMap (obj A) (obj B) 0)
    (one : ∀ A, Z (𝟙 A) = ⟨L.id (obj A),L.closed (obj A)⟩)
    (mul : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
      Z (f ≫ g) = L.zcomp (zero_add (0:ℤ)) (Z g) (Z f))
    (E : ClosedHZeroReadback31 L M) (H : C ⥤ OriginalHZeroObj31 M)
    (j : H ≅ originalFunctor_of_strictClosedZero31 L obj (@Z) one (@mul) ⋙ closedHZeroReadbackFunctor31 E)
    {A B : C} (f : A ⟶ B) :
    actualArrowSquare31 (D:=OriginalHZeroObj31 M) (H.map f) (j.hom.app A) (j.hom.app B)
      (degreeZero (onCycles (E.chain (obj A) (obj B)) 0 (Z f))) :=
  (j.hom.naturality f).trans
    (congrArg (fun z => j.hom.app A ≫ z) (closedHZeroReadbackFunctor31_class E (Z f)))

#print axioms originalHZero_arrowSquare_of_zcomp31
#print axioms originalStrictHZeroReadbackNatIso_square31
end HigherReconstruction.PointRecovery.Morita.Table
end
