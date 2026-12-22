import HigherReconstruction.HHBarCharPrismOriginalNativeBinaryPrefixParity31
import HigherReconstruction.HHBarCharPrismOriginalNativeBinaryInputDifferential31
import HigherReconstruction.HHBarCharPrismOriginalNativeBinaryEndpointProducts31
import HigherReconstruction.HHBarCharPrismOriginalNativeSignedMiddleValue31

/-! Actual pointwise arity-two input contribution, on the same fixed z.
The two d_t input positions, exact signed native middle, and both
original endpoints are now native values. The shifted output and the
previous coefficient have not been identified with this operator. -/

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

theorem originalPrismNativeBinaryInputAndEnds_value31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time j t) (time l t)).X q₁)
    (c : ((deform ad hx hw).reduced (time i t) (time j t)).X q₂) :
    let M := deform ad hx hw
    let W := twistOdd ad hx hw
    let D₀ := source ad
    let g₀ := MatrixBar.g (k := k) (T := T)
    let σ := koszulSign k (p + 1)
    let τ := koszulSign k (q₁ - 1)
    let a₀ := MatrixBar.encode a
    let c₀ := MatrixBar.encode c
    let da := (M.reduced (time j t) (time l t)).d q₁ a
    let dc := (M.reduced (time i t) (time j t)).d q₂ c
    let w : DiagonalBar.Prism.Path k (Index k T) := [(a₀, j), (c₀, i)]
    let L₁ := originalPrismNativeBinaryCoeff31 M ad p (q₁ + 1) q₂ z r i j l t da c
    let L₂ := originalPrismNativeBinaryCoeff31 M ad p q₁ (q₂ + 1) z r i j l t a dc
    let Ua := originalPrismSingletonNativeCoeff31 M ad p q₁ z r j l t a
    let Uc := originalPrismSingletonNativeCoeff31 M ad p q₂ z r i j t c
    let mid := originalPrismNativeSignedMiddleProduct31 M q₁ q₂ i j l t a c
    decode k T (σ • (DiagonalBar.Prism.inside W false l (DiagonalBar.Prism.ev (z.co r) l) w +
        t • DiagonalBar.Prism.inside W true l (DiagonalBar.Prism.ev (z.co r) l) w) +
      σ • DiagonalBar.Prism.front D₀ p (z.co r) w - DiagonalBar.Prism.back D₀ (z.co r) l w) =
      -(σ • L₁.val) +
        σ • (originalPrismSingletonNativeCoeff31 M ad p (q₁ + q₂) z r i l t mid).val -
        σ • (τ • L₂.val) +
        σ • ((koszulSign k ((p + 1) * q₁) • a.val) * Uc.val) -
        (koszulSign k (p + q₁) • Ua.val) * c.val := by
  intro M W D₀ g₀ σ τ a₀ c₀ da dc w L₁ L₂ Ua Uc mid
  have hIn :
      DiagonalBar.Prism.inside W false l (DiagonalBar.Prism.ev (z.co r) l) w +
        t • DiagonalBar.Prism.inside W true l (DiagonalBar.Prism.ev (z.co r) l) w =
      -DiagonalBar.Prism.ev (z.co r) l [(MatrixBar.encode da, j), (c₀, i)] +
        DiagonalBar.Prism.ev (z.co r) l [(D₀.mul (parityX g₀ a₀) c₀, i)] -
        DiagonalBar.Prism.ev (z.co r) l [(parityX g₀ a₀, j), (MatrixBar.encode dc, i)] :=
    originalPrismNativeBinaryInside_inputDifferential31 ad hx hw p q₁ q₂ z r i j l t a c
  have hFirst : decode k T (DiagonalBar.Prism.ev (z.co r) l [(MatrixBar.encode da, j), (c₀, i)]) =
      L₁.val := (originalPrismNativeBinaryCoeff_value31 M ad p (q₁ + 1) q₂ z r i j l t da c).symm
  have hSecond : decode k T (DiagonalBar.Prism.ev (z.co r) l
        [(parityX g₀ a₀, j), (MatrixBar.encode dc, i)]) = τ • L₂.val :=
    originalPrismNativeBinaryCoeff_prefixParity_value31 M ad p q₁ (q₂ + 1) z r i j l t a dc
  let V₀ := DiagonalBar.Prism.ev (z.co r) l [(D₀.mul (parityX g₀ a₀) c₀, i)]
  have hSigned : decode k T (σ • V₀) =
      σ • (originalPrismSingletonNativeCoeff31 M ad p (q₁ + q₂) z r i l t mid).val :=
    originalPrismNativeBinarySignedMiddle_value31 ad hx hw p q₁ q₂ z r i j l t a c
  have hMiddle : σ • decode k T V₀ =
      σ • (originalPrismSingletonNativeCoeff31 M ad p (q₁ + q₂) z r i l t mid).val :=
    ((decode k T).map_smul σ V₀).symm.trans hSigned
  have hFront : decode k T (DiagonalBar.Prism.front D₀ p (z.co r) w) =
      (koszulSign k ((p + 1) * q₁) • a.val) * Uc.val :=
    originalPrismNativeBinary_front_product31 M ad p q₁ q₂ z r i j l t a c
  have hBack : decode k T (DiagonalBar.Prism.back D₀ (z.co r) l w) =
      (koszulSign k (p + q₁) • Ua.val) * c.val :=
    originalPrismNativeBinary_back_product31 M ad p q₁ q₂ z r i j l t a c
  rw [hIn]
  simp only [map_sub, map_add, map_smul, map_neg, smul_sub, smul_add, smul_neg]
  change -(σ • decode k T (DiagonalBar.Prism.ev (z.co r) l [(MatrixBar.encode da, j), (c₀, i)])) +
      σ • decode k T V₀ -
      σ • decode k T (DiagonalBar.Prism.ev (z.co r) l [(parityX g₀ a₀, j), (MatrixBar.encode dc, i)]) +
      σ • decode k T (DiagonalBar.Prism.front D₀ p (z.co r) w) -
      decode k T (DiagonalBar.Prism.back D₀ (z.co r) l w) = _
  rw [hFirst, hMiddle, hSecond, hFront, hBack]

#print axioms originalPrismNativeBinaryInputAndEnds_value31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
