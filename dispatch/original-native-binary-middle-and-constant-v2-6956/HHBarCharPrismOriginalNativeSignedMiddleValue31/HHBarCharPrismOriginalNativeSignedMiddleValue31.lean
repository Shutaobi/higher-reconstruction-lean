import HigherReconstruction.HHBarCharPrismOriginalNativeSignedMiddleEncode31
import HigherReconstruction.HHBarCharPrismOriginalNativeSingletonCoeff31

/-! The middle term of the original arity-two constant face, seen by the
same relative cocycle after its two original native arrows are composed.
The outer sign is still separate. No finite cutoff is used. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

theorem originalPrismNativeBinarySignedMiddle_value31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ : ℤ) (z : Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time j t) (time l t)).X q₁)
    (c : ((deform ad hx hw).reduced (time i t) (time j t)).X q₂) :
    let M := deform ad hx hw
    let c₀ := originalPrismNativeSignedMiddleProduct31 M q₁ q₂ i j l t a c
    decode k T (koszulSign k (p + 1) • DiagonalBar.Prism.ev (z.co r) l
      [((source ad).mul (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a))
        (MatrixBar.encode c), i)]) =
      koszulSign k (p + 1) •
        (originalPrismSingletonNativeCoeff31 M ad p (q₁ + q₂) z r i l t c₀).val := by
  intro M c₀
  have hEncode : MatrixBar.encode c₀ =
      (source ad).mul (parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a))
        (MatrixBar.encode c) :=
    originalPrismNativeSignedMiddleProduct_encode31 M ad q₁ q₂ i j l t a c
  have hRead :
      (originalPrismSingletonNativeCoeff31 M ad p (q₁ + q₂) z r i l t c₀).val =
        decode k T (DiagonalBar.Prism.ev (z.co r) l [(MatrixBar.encode c₀, i)]) :=
    originalPrismSingletonNativeCoeff_value31 M ad p (q₁ + q₂) z r i l t c₀
  rw [map_smul, hRead, hEncode]

#print axioms originalPrismNativeBinarySignedMiddle_value31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
