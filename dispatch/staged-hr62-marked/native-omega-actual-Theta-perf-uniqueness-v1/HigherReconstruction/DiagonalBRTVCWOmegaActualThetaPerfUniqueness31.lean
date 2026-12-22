import HigherReconstruction.DiagonalBRTVCWOmegaActualThetaDoubleLocalization31
import HigherReconstruction.DiagonalBRTVNativeDoubleLocalizationUniqueness31

/-! Actual Θ agrees with the canonical two-localization functor on
the native category and is determined there. A comparison must
provide actual native agreement; it is not assumed for a generic
projection. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh
open BoundedSingularHom (CW73FirstDerivedHomInvariant31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

theorem nativeThetaHZero_afterPerf_fac31 (hCW : CW73FirstDerivedHomInvariant31 k R) :
    ((qAc R ⋙ qPerf31 R) ⋙ nativeThetaHZeroAfterPerf31 k hCW) = nativeThetaHZeroFunctor31 k := by
  calc
    _ = qAc R ⋙ (qPerf31 R ⋙ nativeThetaHZeroAfterPerf31 k hCW) := Functor.assoc _ _ _
    _ = qAc R ⋙ nativeThetaHZeroAfterAc31 k hCW :=
      congrArg (fun F => qAc R ⋙ F)
        (qPerf_lift_fac31 (nativeThetaHZeroAfterAc31 k hCW) (nativeThetaHZeroAfterAc_inverts31 k hCW))
    _ = _ := qAc_lift_fac (nativeThetaHZeroFunctor31 k) (nativeThetaHZero_inverts_quasi31 k hCW)

theorem nativeThetaHZero_afterPerf_unique31 (hCW : CW73FirstDerivedHomInvariant31 k R)
    (G : SecondDerived31 R ⥤ ActualSYHZeroObj31 k R)
    (h : (qAc R ⋙ qPerf31 R) ⋙ G = nativeThetaHZeroFunctor31 k) :
    G = nativeThetaHZeroAfterPerf31 k hCW :=
  nativeDoubleLocalization_unique31 G (nativeThetaHZeroAfterPerf31 k hCW)
    (h.trans (nativeThetaHZero_afterPerf_fac31 k hCW).symm)

#print axioms nativeThetaHZero_afterPerf_fac31
#print axioms nativeThetaHZero_afterPerf_unique31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
