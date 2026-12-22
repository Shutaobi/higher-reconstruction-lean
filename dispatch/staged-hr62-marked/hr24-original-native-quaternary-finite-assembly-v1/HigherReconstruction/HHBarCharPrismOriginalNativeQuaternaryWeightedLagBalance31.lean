import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryWeightedOutput31
import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternarySignedCoefficient31

/-! Weight the checked one-quadruple signed coefficient on its same
native output. Keep the two lag sums explicit at any finite N. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism
open scoped BigOperators

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

def originalPrismNativeQuaternaryBalanceRowValue31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ q₄ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m s : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time m t) (time s t)).X q₁)
    (c : ((deform ad hx hw).reduced (time l t) (time m t)).X q₂)
    (e : ((deform ad hx hw).reduced (time j t) (time l t)).X q₃)
    (h : ((deform ad hx hw).reduced (time i t) (time j t)).X q₄) : ordinary k I :=
  let M := deform ad hx hw
  let σ := koszulSign k (p + 1)
  σ • originalPrismNativeQuaternaryInputRowValue31 ad hx hw p q₁ q₂ q₃ q₄ z r i j l m s t a c e h +
    σ • (originalPrismNativeQuaternaryFront31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h).val - (originalPrismNativeQuaternaryBack31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h).val

theorem originalPrismNativeQuaternaryWeighted_lagBalance31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ q₄ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (N : ℕ) (i j l m s : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time m t) (time s t)).X q₁)
    (c : ((deform ad hx hw).reduced (time l t) (time m t)).X q₂)
    (e : ((deform ad hx hw).reduced (time j t) (time l t)).X q₃)
    (h : ((deform ad hx hw).reduced (time i t) (time j t)).X q₄) :
    let M := deform ad hx hw
    let C := M.reduced (time i t) (time s t)
    let n := p + q₁ + q₂ + q₃ + q₄ - 3
    let W := twistOdd ad hx hw
    let w : DiagonalBar.Prism.Path k (Index k T) := [(MatrixBar.encode a, m), (MatrixBar.encode c, l), (MatrixBar.encode e, j), (MatrixBar.encode h, i)]
    let f := fun r => DiagonalBar.Prism.shifted W p (z.co r) s w
    let Q := fun r => originalPrismNativeQuaternaryBalanceRowValue31 ad hx hw p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
    (C.d n (originalPrismNativeQuaternaryWeighted31 M ad p q₁ q₂ q₃ q₄ z N i j l m s t a c e h)).val = (∑ r ∈ Finset.range N, t ^ r • Q r) - (∑ r ∈ Finset.range N, t ^ r • decode k T (DiagonalBar.Prism.previous f r)) + t • (∑ r ∈ Finset.range N, t ^ r • decode k T (f r)) := by
  intro M C n W w f Q
  let U (r : ℕ) := originalPrismNativeQuaternaryCoeff31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
  have hRow (r : ℕ) : (C.d n (U r)).val = Q r - decode k T (DiagonalBar.Prism.previous f r) + t • decode k T (f r) :=
    originalPrismNativeQuaternarySignedCoefficient31 ad hx hw p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
  have hComm : (∑ r ∈ Finset.range N, t ^ r • (t • decode k T (f r))) =
      t • (∑ r ∈ Finset.range N, t ^ r • decode k T (f r)) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun r _ => smul_comm (t ^ r) t (decode k T (f r)))
  calc
    _ = (∑ r ∈ Finset.range N, t ^ r • (C.d n (U r)).val) :=
      originalPrismNativeQuaternaryWeighted_outputD_sum31 ad hx hw p q₁ q₂ q₃ q₄ z N i j l m s t a c e h
    _ = (∑ r ∈ Finset.range N, t ^ r • (Q r - decode k T (DiagonalBar.Prism.previous f r) + t • decode k T (f r))) :=
      Finset.sum_congr rfl (fun r _ => congrArg (fun y : ordinary k I => t ^ r • y) (hRow r))
    _ = _ := by simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hComm]

#print axioms originalPrismNativeQuaternaryBalanceRowValue31
#print axioms originalPrismNativeQuaternaryWeighted_lagBalance31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
