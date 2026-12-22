import HigherReconstruction.HHBarCharPrismOriginalBinaryFace31
import HigherReconstruction.HHBarCharPrismOriginalNativeSignedMiddleValue31
import HigherReconstruction.HHBarCharPrismOriginalNativeBinaryEndpointProducts31

/-! Constant contribution of the actual original signed operator on one
two-arrow word. This deliberately keeps both raw internal D.d faces,
and reads the middle and the two ends on their original native inputs.
It neither includes shifted/previous terms nor identifies this part
with the full deformed differential. -/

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

theorem originalPrismNativeBinary_constant_value31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ : ℤ) (z : Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time j t) (time l t)).X q₁)
    (c : ((deform ad hx hw).reduced (time i t) (time j t)).X q₂) :
    let M := deform ad hx hw
    let D₀ := source ad
    let g₀ := MatrixBar.g (k := k) (T := T)
    let σ := koszulSign k (p + 1)
    let a₀ := MatrixBar.encode a
    let c₀ := MatrixBar.encode c
    let w : DiagonalBar.Prism.Path k (Index k T) := [(a₀, j), (c₀, i)]
    let Ua := originalPrismSingletonNativeCoeff31 M ad p q₁ z r j l t a
    let Uc := originalPrismSingletonNativeCoeff31 M ad p q₂ z r i j t c
    let m := originalPrismNativeSignedMiddleProduct31 M q₁ q₂ i j l t a c
    decode k T (σ • DiagonalBar.Prism.inside (twistOdd ad hx hw) false l
        (DiagonalBar.Prism.ev (z.co r) l) w +
      σ • DiagonalBar.Prism.front D₀ p (z.co r) w - DiagonalBar.Prism.back D₀ (z.co r) l w) =
      -(σ • decode k T (DiagonalBar.Prism.ev (z.co r) l [(D₀.d a₀, j), (c₀, i)])) +
        σ • (originalPrismSingletonNativeCoeff31 M ad p (q₁ + q₂) z r i l t m).val -
        σ • decode k T (DiagonalBar.Prism.ev (z.co r) l [(parityX g₀ a₀, j), (D₀.d c₀, i)]) +
        σ • ((koszulSign k ((p + 1) * q₁) • a.val) * Uc.val) -
        (koszulSign k (p + q₁) • Ua.val) * c.val := by
  intro M D₀ g₀ σ a₀ c₀ w Ua Uc m
  have hInside :
      DiagonalBar.Prism.inside (twistOdd ad hx hw) false l (DiagonalBar.Prism.ev (z.co r) l) w =
        -DiagonalBar.Prism.ev (z.co r) l [(D₀.d a₀, j), (c₀, i)] +
          DiagonalBar.Prism.ev (z.co r) l [(D₀.mul (parityX g₀ a₀) c₀, i)] -
          DiagonalBar.Prism.ev (z.co r) l [(parityX g₀ a₀, j), (D₀.d c₀, i)] :=
    originalPrism_inside_pair_constant31 (twistOdd ad hx hw) (z.co r) i j l a₀ c₀
  let V₀ := DiagonalBar.Prism.ev (z.co r) l [(D₀.mul (parityX g₀ a₀) c₀, i)]
  have hSigned :
      decode k T (σ • V₀) =
        σ • (originalPrismSingletonNativeCoeff31 M ad p (q₁ + q₂) z r i l t m).val :=
    originalPrismNativeBinarySignedMiddle_value31 ad hx hw p q₁ q₂ z r i j l t a c
  have hMiddle :
      σ • decode k T V₀ =
        σ • (originalPrismSingletonNativeCoeff31 M ad p (q₁ + q₂) z r i l t m).val :=
    ((decode k T).map_smul σ V₀).symm.trans hSigned
  have hFront : decode k T (DiagonalBar.Prism.front D₀ p (z.co r) w) =
      (koszulSign k ((p + 1) * q₁) • a.val) * Uc.val :=
    originalPrismNativeBinary_front_product31 M ad p q₁ q₂ z r i j l t a c
  have hBack : decode k T (DiagonalBar.Prism.back D₀ (z.co r) l w) =
      (koszulSign k (p + q₁) • Ua.val) * c.val :=
    originalPrismNativeBinary_back_product31 M ad p q₁ q₂ z r i j l t a c
  rw [hInside]
  simp only [map_sub, map_add, map_smul, map_neg, smul_sub, smul_add, smul_neg]
  change -(σ • decode k T (DiagonalBar.Prism.ev (z.co r) l [(D₀.d a₀, j), (c₀, i)])) +
      σ • decode k T V₀ -
      σ • decode k T (DiagonalBar.Prism.ev (z.co r) l [(parityX g₀ a₀, j), (D₀.d c₀, i)]) +
      σ • decode k T (DiagonalBar.Prism.front D₀ p (z.co r) w) -
      decode k T (DiagonalBar.Prism.back D₀ (z.co r) l w) = _
  rw [hMiddle, hFront, hBack]

#print axioms originalPrismNativeBinary_constant_value31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
