import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryInnerRowValue31
import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryEndpoints31
import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryPreviousRead31
import HigherReconstruction.HHBarCharPrismOriginalSingletonNativeInputEncodeD31

/-! A single fixed original native four-arrow coefficient, including
its exact signed native endpoints and seven inner terms. The original
previous and t-scaled shifted terms are kept separate. -/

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

theorem originalPrismNativeQuaternarySignedCoefficient31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ q₄ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m s : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time m t) (time s t)).X q₁)
    (c : ((deform ad hx hw).reduced (time l t) (time m t)).X q₂)
    (e : ((deform ad hx hw).reduced (time j t) (time l t)).X q₃)
    (h : ((deform ad hx hw).reduced (time i t) (time j t)).X q₄) :
    let M := deform ad hx hw
    let C := M.reduced (time i t) (time s t)
    let n := p + q₁ + q₂ + q₃ + q₄ - 3
    let W := twistOdd ad hx hw
    let σ := koszulSign k (p + 1)
    let w : DiagonalBar.Prism.Path k (Index k T) :=
      [(MatrixBar.encode a, m), (MatrixBar.encode c, l), (MatrixBar.encode e, j), (MatrixBar.encode h, i)]
    let f := fun d => DiagonalBar.Prism.shifted W p (z.co d) s w
    let U := originalPrismNativeQuaternaryCoeff31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
    (C.d n U).val =
      σ • originalPrismNativeQuaternaryInputRowValue31 ad hx hw p q₁ q₂ q₃ q₄ z r i j l m s t a c e h +
        σ • (originalPrismNativeQuaternaryFront31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h).val -
        (originalPrismNativeQuaternaryBack31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h).val -
        decode k T (DiagonalBar.Prism.previous f r) + t • decode k T (f r) := by
  intro M C n W σ w f U
  let F := z.co r
  let a₀ := MatrixBar.encode a
  let c₀ := MatrixBar.encode c
  let e₀ := MatrixBar.encode e
  let h₀ := MatrixBar.encode h
  let Pa := parityX (MatrixBar.g (k := k) (T := T)) a₀
  let Pc := parityX (MatrixBar.g (k := k) (T := T)) c₀
  let Pe := parityX (MatrixBar.g (k := k) (T := T)) e₀
  let da := (M.reduced (time m t) (time s t)).d q₁ a
  let dc := (M.reduced (time l t) (time m t)).d q₂ c
  let de := (M.reduced (time j t) (time l t)).d q₃ e
  let dh := (M.reduced (time i t) (time j t)).d q₄ h
  let v₀ := DiagonalBar.Prism.ev F s w
  let S := W.shear s i v₀
  let Z := DiagonalBar.Prism.inside W false s (DiagonalBar.Prism.ev F s) w
  let A := DiagonalBar.Prism.front (source ad) p F w
  let B := DiagonalBar.Prism.back (source ad) F s w
  let P := DiagonalBar.Prism.previous f r
  let J := originalPrismQuaternaryInputRow31 ad F i j l m s a₀ c₀ e₀ h₀
      (MatrixBar.encode da) (MatrixBar.encode dc) (MatrixBar.encode de) (MatrixBar.encode dh)
  let E := DiagonalBar.Prism.ev F s [(W.shear s m a₀, m), (c₀, l), (e₀, j), (h₀, i)] + DiagonalBar.Prism.ev F s [(Pa, m), (W.shear m l c₀, l), (e₀, j), (h₀, i)] +
      DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (W.shear l j e₀, j), (h₀, i)] + DiagonalBar.Prism.ev F s [(Pa, m), (Pc, l), (Pe, j), (W.shear j i h₀, i)]
  have hU : MatrixBar.encode U = v₀ :=
    originalPrismNativeQuaternaryCoeff_encode31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
  have hEnc : MatrixBar.encode (C.d n U) =
      (source ad).d (MatrixBar.encode U) + t • W.shear s i (MatrixBar.encode U) :=
    originalPrismSingletonNativeInput_encodeD31 ad hx hw n i s t U
  have hD : (C.d n U).val = decode k T ((source ad).d v₀ + t • S) := by
    rw [hU] at hEnc
    exact (MatrixBar.read_encode (C.d n U)).symm.trans (congrArg (decode k T) hEnc)
  have hZ : (source ad).d v₀ = σ • Z + σ • A - B - P := z.cocycle s w r
  have hRow : Z - t • E = J :=
    originalPrismNativeQuaternaryConstant_subShears31 ad hx hw p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
  have hShift : f r = S + σ • E := by
    have hPrev : DiagonalBar.Prism.previous f (r + 1) = W.shear s i (MatrixBar.encode U) + σ • E :=
      originalPrismNativeQuaternaryPrevious_succ31 ad hx hw p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
    rw [hU] at hPrev
    exact hPrev
  have hRaw : (source ad).d v₀ + t • S = σ • J + σ • A - B - P + t • f r := by
    rw [← hRow, hZ, hShift]
    simp only [smul_add, smul_sub]
    rw [smul_comm t σ E]
    abel
  have hJ : decode k T J = originalPrismNativeQuaternaryInputRowValue31 ad hx hw p q₁ q₂ q₃ q₄ z r i j l m s t a c e h :=
    originalPrismNativeQuaternaryInputRow_decode31 ad hx hw p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
  have hA : decode k T A = (originalPrismNativeQuaternaryFront31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h).val :=
    originalPrismNativeQuaternaryFront_read31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
  have hB : decode k T B = (originalPrismNativeQuaternaryBack31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h).val :=
    originalPrismNativeQuaternaryBack_read31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
  calc
    _ = decode k T ((source ad).d v₀ + t • S) := hD
    _ = decode k T (σ • J + σ • A - B - P + t • f r) := congrArg (decode k T) hRaw
    _ = σ • decode k T J + σ • decode k T A - decode k T B - decode k T P + t • decode k T (f r) := by
      simp only [map_add, map_sub, map_smul]
    _ = _ := by rw [hJ, hA, hB]

#print axioms originalPrismNativeQuaternarySignedCoefficient31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
