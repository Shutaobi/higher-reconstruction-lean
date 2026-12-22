import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryInputRowValue31
import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryEndpoints31
import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryOutputD31

/-! The signed coefficient identity on the fixed original native ternary.
Keep the exact lag and shifted correction explicit so weighting and
cutoff cancellation can be consumed separately. -/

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

theorem originalPrismNativeTernarySignedCoefficient31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    let C := M.reduced (time i t) (time m t)
    let n := p + q₁ + q₂ + q₃ - 2
    let W := twistOdd ad hx hw
    let σ := koszulSign k (p + 1)
    let w : DiagonalBar.Prism.Path k (Index k T) := [(MatrixBar.encode a, l), (MatrixBar.encode c, j), (MatrixBar.encode e, i)]
    let f := fun s => DiagonalBar.Prism.shifted W p (z.co s) m w
    let U' := originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r i j l m t a c e
    (C.d n U').val =
      σ • originalPrismNativeTernaryInputRowValue31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e +
        σ • (originalPrismNativeTernaryFront31 M ad p q₁ q₂ q₃ z r i j l m t a c e).val -
        (originalPrismNativeTernaryBack31 M ad p q₁ q₂ q₃ z r i j l m t a c e).val -
        decode k T (DiagonalBar.Prism.previous f r) + t • decode k T (f r) := by
  intro M C n W σ w f U'
  let a₀ := MatrixBar.encode a
  let c₀ := MatrixBar.encode c
  let e₀ := MatrixBar.encode e
  let da := (M.reduced (time l t) (time m t)).d q₁ a
  let dc := (M.reduced (time j t) (time l t)).d q₂ c
  let de := (M.reduced (time i t) (time j t)).d q₃ e
  let F := z.co r
  let v := DiagonalBar.Prism.ev F m w
  let S := W.shear m i v
  let I₀ := DiagonalBar.Prism.inside W false m (DiagonalBar.Prism.ev F m) w
  let I₁ := DiagonalBar.Prism.inside W true m (DiagonalBar.Prism.ev F m) w
  let J := I₀ + t • I₁
  let A := DiagonalBar.Prism.front (source ad) p F w
  let B := DiagonalBar.Prism.back (source ad) F m w
  let P' := DiagonalBar.Prism.previous f r
  have hD : (C.d n U').val = decode k T ((source ad).d v + t • S) :=
    originalPrismNativeTernaryOutputD_value31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e
  have hZ : (source ad).d v = σ • I₀ + σ • A - B - P' := z.cocycle m w r
  have hShift : f r = S - σ • I₁ := rfl
  have hRaw : (source ad).d v + t • S = σ • J + σ • A - B - P' + t • f r := by
    change (source ad).d v + t • S = σ • (I₀ + t • I₁) + σ • A - B - P' + t • f r
    rw [hZ, hShift]
    simp only [smul_add, smul_sub]
    rw [smul_comm t σ I₁]
    abel
  have hI : J = originalPrismTernaryInputDifferentialRow31 ad F i j l m a₀ c₀ e₀
        (MatrixBar.encode da) (MatrixBar.encode dc) (MatrixBar.encode de) :=
    originalPrismNativeTernaryInside_inputDifferential31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e
  have hJ : decode k T J = originalPrismNativeTernaryInputRowValue31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e :=
    (congrArg (decode k T) hI).trans (originalPrismNativeTernaryInputRow_decode31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e)
  have hA : decode k T A = (originalPrismNativeTernaryFront31 M ad p q₁ q₂ q₃ z r i j l m t a c e).val :=
    originalPrismNativeTernaryFront_read31 M ad p q₁ q₂ q₃ z r i j l m t a c e
  have hB : decode k T B = (originalPrismNativeTernaryBack31 M ad p q₁ q₂ q₃ z r i j l m t a c e).val :=
    originalPrismNativeTernaryBack_read31 M ad p q₁ q₂ q₃ z r i j l m t a c e
  calc
    _ = decode k T ((source ad).d v + t • S) := hD
    _ = decode k T (σ • J + σ • A - B - P' + t • f r) := congrArg (decode k T) hRaw
    _ = σ • decode k T J + σ • decode k T A - decode k T B - decode k T P' + t • decode k T (f r) := by
      simp only [map_add, map_sub, map_smul]
    _ = _ := by rw [hJ, hA, hB]

#print axioms originalPrismNativeTernarySignedCoefficient31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
