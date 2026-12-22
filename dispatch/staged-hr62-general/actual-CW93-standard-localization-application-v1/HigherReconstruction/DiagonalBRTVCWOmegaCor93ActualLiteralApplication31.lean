import HigherReconstruction.DiagonalBRTVCWOmegaCor93NativeVerdierSource31
import HigherReconstruction.DiagonalBRTVCWOmegaCor93LiteralStageZero31

/-! The exact final glue from the published named comparison at the
same ordinary stage-zero arrows. No arbitrary fullness, chain
equivalence or unspecified compatibility is part of the input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh BoundedQuotient PointRecovery.Morita
open CWArityRows31 (actualCW73FirstDerivedHomInvariant31)
open TableHomLift31 (liftTable)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "CW" => actualCW73FirstDerivedHomInvariant31 (R:=R) k

theorem nativeThetaAfterPerf_of_literal_CW93_31
    (C : SecondDerived31 R ≌ ActualSYHZeroObj31 k R)
    (e : ∀ A : BoundedCoh R, C.functor.obj ((qAc R ⋙ qPerf31 R).obj A) ≅
      (nativeThetaHZeroFunctor31 k).obj A)
    (h : CW93OrdinaryStageZero31 k C e) :
    (nativeThetaHZeroAfterPerf31 k CW).IsEquivalence :=
  nativeThetaAfterPerf_of_canonical_CW93_31 k C (nativeCW93_iso_of_literal_ordinary31 k C e h)

def nativeWordActualSYArrow_of_literal_CW93_31
    (C : SecondDerived31 R ≌ ActualSYHZeroObj31 k R)
    (e : ∀ A : BoundedCoh R, C.functor.obj ((qAc R ⋙ qPerf31 R).obj A) ≅
      (nativeThetaHZeroFunctor31 k).obj A)
    (h : CW93OrdinaryStageZero31 k C e) :
    (nativeWordTable31 k (nativePerfectK31 R)).Arrow (liftTable (actualSYTable31 k (R:=R))) :=
  nativeWordActualSYArrow_of_canonical_CW93_31 k C (nativeCW93_iso_of_literal_ordinary31 k C e h)

#print axioms nativeThetaAfterPerf_of_literal_CW93_31
#print axioms nativeWordActualSYArrow_of_literal_CW93_31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
