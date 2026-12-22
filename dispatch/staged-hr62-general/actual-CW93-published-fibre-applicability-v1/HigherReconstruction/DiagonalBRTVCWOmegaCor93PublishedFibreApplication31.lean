import HigherReconstruction.DiagonalBRTVCWOmegaCor93ActualLiteralApplication31
import HigherReconstruction.DiagonalBRTVFibreCW93Base31

/-! The exact named finite external comparison, applied to the actual
local hypersurface fibre. Chen–Keller–Wang–Wang, arXiv:2109.11278v3,
§7.2 and Prop. 7.3, Eq. (9.1) and Prop. 9.1, Cor. 9.3 and
Remark 9.4(1). At E=k the semisimple input is the given coefficient
field. The source is the genuinely computed perfect-cone localization
and the target is the genuine finite SY H⁰. The external comparison
is supplied as a theorem argument; there is no project axiom or
postulated fullness of the descended Θ. The exact ordinary-arrow
normalization selects the published comparison, not a random
equivalence of its source and target categories. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh BoundedQuotient PointRecovery.Morita
open TableHomLift31 (liftTable)
open MvPowerSeries FormalDiagonalHessian
universe u v
variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]

structure CW93PublishedFiniteChoice31 where
  reference : SecondDerived31 R ≌ ActualSYHZeroObj31 k R
  obj_eq : ∀ A : BoundedCoh R, reference.functor.obj ((qAc R ⋙ qPerf31 R).obj A) =
    (nativeThetaHZeroFunctor31 k).obj A
  ordinary_stageZero : CW93OrdinaryStageZero31 k reference (fun A => eqToIso (obj_eq A))

def CW93PublishedFiniteStatement31 : Prop :=
  IsNoetherianRing R → Function.Injective (algebraMap k R) → Nonempty (CW93PublishedFiniteChoice31 k R)

variable {k R} {I : Type v} [Fintype I] [IsLocalRing R] {F : P k I}

def nativeCW93PublishedChoice_on_fibre31 (s : Fibre k R F)
    (externalCW93 : CW93PublishedFiniteStatement31 k R) : CW93PublishedFiniteChoice31 k R :=
  Classical.choice (externalCW93 (fibre_CW93_base31 s).1 (fibre_CW93_base31 s).2)

def nativeWordActualSYArrow_on_fibre_of_publishedCW93_31 (s : Fibre k R F)
    (externalCW93 : CW93PublishedFiniteStatement31 k R) :
    (nativeWordTable31 k (nativePerfectK31 R)).Arrow (liftTable (actualSYTable31 k (R:=R))) :=
  let c := nativeCW93PublishedChoice_on_fibre31 s externalCW93
  nativeWordActualSYArrow_of_literal_CW93_31 k c.reference (fun A => eqToIso (c.obj_eq A)) c.ordinary_stageZero

#print axioms nativeCW93PublishedChoice_on_fibre31
#print axioms nativeWordActualSYArrow_on_fibre_of_publishedCW93_31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
