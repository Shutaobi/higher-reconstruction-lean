import HigherReconstruction.DiagonalBRTVCWOmegaCor93ActualLiteralApplication31
import HigherReconstruction.DiagonalBRTVCWOmegaCor93PublicationOrdinary31
import HigherReconstruction.DiagonalBRTVFibreCW93Base31

/-! Named external input: the finite restriction of the comparison
induced by ιΘ (Chen–Keller–Wang–Wang arXiv:2109.11278v3, Prop. 7.3,
Prop. 9.1, Cor. 9.3 and Remark 9.4(1)). This does not assume literal
endpoint equality or native stage-zero compatibility. Those are read
internally by comparison with the genuine raw ordinary functor. The
actual local ring supplies noetherianity and the injective coefficient
map; the given field is the semisimple E. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh BoundedQuotient PointRecovery.Morita
open TableHomLift31 (liftTable)
open MvPowerSeries FormalDiagonalHessian
universe u v
variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]

structure CW93PublishedFiniteChoice31 where
  reference : SecondDerived31 R ≌ ActualSYHZeroObj31 k R
  inducedByIotaTheta : (qAc R ⋙ qPerf31 R) ⋙ reference.functor ≅ cw93PublicationOrdinaryFunctor31 k (R:=R)

def CW93PublishedFiniteStatement31 : Prop :=
  IsNoetherianRing R → Function.Injective (algebraMap k R) → Nonempty (CW93PublishedFiniteChoice31 k R)

variable {k R}

def CW93PublishedFiniteChoice31.nativeComparison (c : CW93PublishedFiniteChoice31 k R) :
    (qAc R ⋙ qPerf31 R) ⋙ c.reference.functor ≅ nativeThetaHZeroFunctor31 k :=
  c.inducedByIotaTheta ≪≫ eqToIso (cw93PublicationOrdinaryFunctor_eq_native31 k (R:=R))

theorem CW93PublishedFiniteChoice31.nativeOrdinaryStageZero (c : CW93PublishedFiniteChoice31 k R) :
    CW93OrdinaryStageZero31 k c.reference (fun A => c.nativeComparison.app A) :=
  nativeCW93_literal_ordinary_of_iso31 k c.reference c.nativeComparison

variable {I : Type v} [Fintype I] [IsLocalRing R] {F : P k I}

def nativeCW93PublishedChoice_on_fibre31 (s : Fibre k R F)
    (externalCW93 : CW93PublishedFiniteStatement31 k R) : CW93PublishedFiniteChoice31 k R :=
  Classical.choice (externalCW93 (fibre_CW93_base31 s).1 (fibre_CW93_base31 s).2)

def nativeWordActualSYArrow_on_fibre_of_publishedCW93_31 (s : Fibre k R F)
    (externalCW93 : CW93PublishedFiniteStatement31 k R) :
    (nativeWordTable31 k (nativePerfectK31 R)).Arrow (liftTable (actualSYTable31 k (R:=R))) :=
  let c := nativeCW93PublishedChoice_on_fibre31 s externalCW93
  nativeWordActualSYArrow_of_literal_CW93_31 k c.reference (fun A => c.nativeComparison.app A)
    c.nativeOrdinaryStageZero

#print axioms CW93PublishedFiniteChoice31.nativeOrdinaryStageZero
#print axioms nativeCW93PublishedChoice_on_fibre31
#print axioms nativeWordActualSYArrow_on_fibre_of_publishedCW93_31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
