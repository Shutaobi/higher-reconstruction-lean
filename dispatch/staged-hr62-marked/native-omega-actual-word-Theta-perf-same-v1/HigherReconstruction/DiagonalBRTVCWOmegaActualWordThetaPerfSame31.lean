import HigherReconstruction.DiagonalBRTVCWOmegaActualWordNativeSame31
import HigherReconstruction.DiagonalBRTVNativeWordHZeroDoubleLocalization31
import HigherReconstruction.DiagonalBRTVCWOmegaActualThetaPerfUniqueness31

/-! Exact same-source compatibility on the entire second ordinary
localization. Native word evaluation uses the canonical native chain
map and the literal actual SY Θ. No quasi-equivalence or original
marked Hochschild comparison is inferred from this equality. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh BoundedQuotient
open BoundedSingularHom (CW73FirstDerivedHomInvariant31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "K" => nativePerfectK31 R

theorem nativeWordHZero_afterPerf_fac31 :
    (qAc R ⋙ qPerf31 R) ⋙ wordImageAfterPerf31 k =
      wordHZeroChainFunctor31 k K := by
  calc
    _ = qAc R ⋙ (qPerf31 R ⋙ wordImageAfterPerf31 k) := Functor.assoc _ _ _
    _ = qAc R ⋙ wordImageAfterAc31 k :=
      congrArg (fun F => qAc R ⋙ F)
        (qPerf_lift_fac31 (wordImageAfterAc31 k) (wordImageAfterAc_inverts_perfectCone31 k))
    _ = _ := wordImageAfterAc_fac31 k

variable (hCW : CW73FirstDerivedHomInvariant31 k R)

theorem actualSYWordTheta_afterPerf_same31 :
    wordImageAfterPerf31 k ⋙
        (actualSYWordHZeroFunctor31 k hCW ⋙ actualSYHZeroFromTable31 k) =
      nativeThetaHZeroAfterPerf31 k hCW := by
  let E := actualSYWordHZeroFunctor31 k hCW ⋙ actualSYHZeroFromTable31 k
  apply nativeThetaHZero_afterPerf_unique31 k hCW
  calc
    _ = ((qAc R ⋙ qPerf31 R) ⋙ wordImageAfterPerf31 k) ⋙ E :=
      (Functor.assoc _ _ _).symm
    _ = wordHZeroChainFunctor31 k K ⋙ E :=
      congrArg (fun F => F ⋙ E) (nativeWordHZero_afterPerf_fac31 k (R:=R))
    _ = _ := actualSYWordNative_functor_same31 k hCW

#print axioms nativeWordHZero_afterPerf_fac31
#print axioms actualSYWordTheta_afterPerf_same31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
