import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryInputInterpolation31
import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryInputDifferentialValues31
import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryAdjacentMerges31

/-! Decode the one fixed original ternary inner row into the native
three d_t replacement values and the genuine two adjacent merges.
Neither endpoint's theta sign is included in the inner row. -/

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

def originalPrismNativeTernaryInputRowValue31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) : ordinary k I :=
    let M := deform ad hx hw
    let da := (M.reduced (time l t) (time m t)).d q₁ a
    let dc := (M.reduced (time j t) (time l t)).d q₂ c
    let de := (M.reduced (time i t) (time j t)).d q₃ e
    let ac := originalPrismNativeSignedMiddleProduct31 M q₁ q₂ j l m t a c
    let ce := originalPrismNativeSignedMiddleProduct31 M q₂ q₃ i j l t c e
    let s₁ := koszulSign k (q₁ - 1)
    let s₂ := koszulSign k (q₂ - 1)
    let V₁ := (originalPrismNativeTernaryCoeff31 M ad p (q₁ + 1) q₂ q₃ z r i j l m t da c e).val
    let V₂ := (originalPrismNativeTernaryCoeff31 M ad p q₁ (q₂ + 1) q₃ z r i j l m t a dc e).val
    let V₃ := (originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ (q₃ + 1) z r i j l m t a c de).val
    let A₁ := (originalPrismNativeBinaryCoeff31 M ad p (q₁ + q₂) q₃ z r i j m t ac e).val
    let A₂ := (originalPrismNativeBinaryCoeff31 M ad p q₁ (q₂ + q₃) z r i l m t a ce).val
    show ordinary k I from -V₁ + A₁ - s₁ • V₂ + s₁ • A₂ - s₁ • (s₂ • V₃)

theorem originalPrismNativeTernaryInputRow_decode31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    let F := z.co r
    let a₀ := MatrixBar.encode a
    let c₀ := MatrixBar.encode c
    let e₀ := MatrixBar.encode e
    let da := (M.reduced (time l t) (time m t)).d q₁ a
    let dc := (M.reduced (time j t) (time l t)).d q₂ c
    let de := (M.reduced (time i t) (time j t)).d q₃ e
    decode k T (originalPrismTernaryInputDifferentialRow31 ad F i j l m a₀ c₀ e₀
        (MatrixBar.encode da) (MatrixBar.encode dc) (MatrixBar.encode de)) =
      originalPrismNativeTernaryInputRowValue31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e := by
  intro M F a₀ c₀ e₀ da dc de
  let Pa := parityX (MatrixBar.g (k := k) (T := T)) a₀
  let Pc := parityX (MatrixBar.g (k := k) (T := T)) c₀
  let E₁ := DiagonalBar.Prism.ev F m [(MatrixBar.encode da, l), (c₀, j), (e₀, i)]
  let E₂ := DiagonalBar.Prism.ev F m [(Pa, l), (MatrixBar.encode dc, j), (e₀, i)]
  let E₃ := DiagonalBar.Prism.ev F m [(Pa, l), (Pc, j), (MatrixBar.encode de, i)]
  let R₁ := DiagonalBar.Prism.ev F m [((source ad).mul Pa c₀, j), (e₀, i)]
  let R₂ := DiagonalBar.Prism.ev F m [(Pa, l), ((source ad).mul Pc e₀, i)]
  let ac := originalPrismNativeSignedMiddleProduct31 M q₁ q₂ j l m t a c
  let ce := originalPrismNativeSignedMiddleProduct31 M q₂ q₃ i j l t c e
  let s₁ := koszulSign k (q₁ - 1)
  let s₂ := koszulSign k (q₂ - 1)
  let V₁ := (originalPrismNativeTernaryCoeff31 M ad p (q₁ + 1) q₂ q₃ z r i j l m t da c e).val
  let V₂ := (originalPrismNativeTernaryCoeff31 M ad p q₁ (q₂ + 1) q₃ z r i j l m t a dc e).val
  let V₃ := (originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ (q₃ + 1) z r i j l m t a c de).val
  let A₁ := (originalPrismNativeBinaryCoeff31 M ad p (q₁ + q₂) q₃ z r i j m t ac e).val
  let A₂ := (originalPrismNativeBinaryCoeff31 M ad p q₁ (q₂ + q₃) z r i l m t a ce).val
  have hD : decode k T E₁ = V₁ ∧ decode k T E₂ = s₁ • V₂ ∧
      decode k T E₃ = s₁ • (s₂ • V₃) :=
    originalPrismNativeTernaryInputDifferential_values31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e
  have hA₁ : decode k T R₁ = A₁ := originalPrismNativeTernary_firstMerge_value31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e
  have hA₂ : decode k T R₂ = s₁ • A₂ := originalPrismNativeTernary_secondMerge_value31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e
  obtain ⟨h₁, h₂, h₃⟩ := hD
  change decode k T (-E₁ + R₁ - E₂ + R₂ - E₃) = -V₁ + A₁ - s₁ • V₂ + s₁ • A₂ - s₁ • (s₂ • V₃)
  simp only [map_neg, map_add, map_sub, h₁, h₂, h₃, hA₁, hA₂]

#print axioms originalPrismNativeTernaryInputRowValue31
#print axioms originalPrismNativeTernaryInputRow_decode31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
