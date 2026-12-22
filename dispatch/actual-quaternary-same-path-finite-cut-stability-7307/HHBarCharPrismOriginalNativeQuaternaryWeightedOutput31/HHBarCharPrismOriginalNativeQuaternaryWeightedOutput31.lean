import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryCoeff31

/-! Actual fixed quaternary finite output in the original native Hom
and linearity of its same-fibre native output differential. -/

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

def originalPrismNativeQuaternaryWeighted31 (M : Omission T b) (ad : Adapted T b)
    (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ q₄ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (N : ℕ) (i j l m s : Bool) (t : k)
    (a : (M.reduced (time m t) (time s t)).X q₁)
    (c : (M.reduced (time l t) (time m t)).X q₂)
    (e : (M.reduced (time j t) (time l t)).X q₃)
    (h : (M.reduced (time i t) (time j t)).X q₄) : (M.reduced (time i t) (time s t)).X (p + q₁ + q₂ + q₃ + q₄ - 3) :=
  ∑ r ∈ Finset.range N, t ^ r • originalPrismNativeQuaternaryCoeff31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h

theorem originalPrismNativeQuaternaryWeighted_outputD_sum31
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
    let U : ℕ → C.X n := fun r => originalPrismNativeQuaternaryCoeff31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
    (C.d n (originalPrismNativeQuaternaryWeighted31 M ad p q₁ q₂ q₃ q₄ z N i j l m s t a c e h)).val =
      ∑ r ∈ Finset.range N, t ^ r • (C.d n (U r)).val := by
  intro M C n U
  let L : C.X n →ₗ[k] ordinary k I := (space k T (n + 1)).subtype.comp (C.d n)
  change L (∑ r ∈ Finset.range N, t ^ r • U r) = ∑ r ∈ Finset.range N, t ^ r • L (U r)
  simp only [map_sum, map_smul]

#print axioms originalPrismNativeQuaternaryWeighted31
#print axioms originalPrismNativeQuaternaryWeighted_outputD_sum31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
