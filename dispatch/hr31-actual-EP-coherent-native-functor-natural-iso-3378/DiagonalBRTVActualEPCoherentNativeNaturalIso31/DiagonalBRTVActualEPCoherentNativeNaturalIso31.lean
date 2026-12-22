import HigherReconstruction.DiagonalBRTVActualEPCokerNativeVerdierCore31
import HigherReconstruction.DiagonalBRTVActualSYLiteralCokerTypedSquares31

/-! The inverse comparison is natural on the whole ordinary coherent
category, before choosing any literal matrix labels or compiling two
competing descriptions of their Hom. The components are the same
mapped inverse and the actual equivalence unit from the EP core. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh
universe u v w a b c

/-- Construct the natural isomorphism before specializing any objects.
Its components contain exactly the mapped inverse and the unit. -/
def epInverseWhiskeredIso31 {A : Type u} {C : Type v} {D : Type w}
    [Category.{a} A] [Category.{b} C] [Category.{c} D] (E : C ≌ D)
    (P : A ⥤ C) (G : A ⥤ D) (j : P ⋙ E.functor ≅ G) : G ⋙ E.inverse ≅ P :=
  NatIso.ofComponents
    (fun X => E.inverse.mapIso (j.app X).symm ≪≫ E.unitIso.symm.app (P.obj X))
    (fun {X Y} f =>
      actualArrowSquare_whiskerBack31 (A:=P.obj X) (B:=P.obj Y)
        (X:=G.obj X) (Y:=G.obj Y) E (P.map f) (G.map f)
        (j.inv.app X) (j.inv.app Y) (j.inv.naturality f))

theorem epInverseWhiskeredIso_hom31 {A : Type u} {C : Type v} {D : Type w}
    [Category.{a} A] [Category.{b} C] [Category.{c} D] (E : C ≌ D)
    (P : A ⥤ C) (G : A ⥤ D) (j : P ⋙ E.functor ≅ G) (X : A) :
    (epInverseWhiskeredIso31 E P G j).hom.app X =
      E.inverse.map (j.inv.app X) ≫ E.unitIso.inv.app (P.obj X) := rfl

variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F)
variable (hCW : CW93PublishedFiniteStatement31 k R)
set_option maxRecDepth 4300

def EPActualCoherentNativeSecondIso31 :
    actualSYCoherentProjectionFunctor31 k (R:=R) ⋙ (actualSYReferenceSecondEquiv31 k s hCW).inverse ≅
      typedCoherentSecond31 R :=
  epInverseWhiskeredIso31 (actualSYReferenceSecondEquiv31 k s hCW)
    (typedCoherentSecond31 R) (actualSYCoherentProjectionFunctor31 k)
    (actualSYReferenceSecondFunctor_coherentIso31 k)

#print axioms epInverseWhiskeredIso31
#print axioms epInverseWhiskeredIso_hom31
#print axioms EPActualCoherentNativeSecondIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
