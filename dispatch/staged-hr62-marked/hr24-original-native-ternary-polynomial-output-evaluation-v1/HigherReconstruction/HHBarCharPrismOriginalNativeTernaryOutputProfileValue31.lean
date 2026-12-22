import HigherReconstruction.HHBarCharPrismOriginalNativeCoeffProfiles31
import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryWeightedOutput31

/-! Polynomial.value of a profile of the same native fixed-ternary
output agrees at the same t with each sufficiently long native finite
sum. The hypothesis is a profile of those exact coefficients, not a
joint completed output or a family over independent fibre parameters. -/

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

theorem originalPrismNativeTernaryProfile_valueWeighted31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    ∀ (P : OriginalPrismCoeffProfile31
        (fun r => originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r i j l m t a c e))
      (N : ℕ), P.bound ≤ N →
      _root_.HigherReconstruction.Characteristic.Polynomial.value t P.poly =
        originalPrismNativeTernaryWeighted31 M ad p q₁ q₂ q₃ z N i j l m t a c e := by
  intro M P N hN
  let C := M.reduced (time i t) (time m t)
  let n := p + q₁ + q₂ + q₃ - 2
  calc
    _ = ∑ r ∈ Finset.range N, t ^ r • P.poly r :=
      _root_.HigherReconstruction.Characteristic.Polynomial.value_range t P.poly N
        (fun r hr => P.tail r (hN.trans hr))
    _ = _ := Finset.sum_congr rfl
      (fun r _ => congrArg (fun y : C.X n => t ^ r • y) (P.read r))

#print axioms originalPrismNativeTernaryProfile_valueWeighted31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
