import HigherReconstruction.HHBarCharPrismOriginalNativeCoeffProfiles31
import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryOutputSupport31

/-! Polynomial.value on the actual output profile of one original
native quadruple. t, the four arrows, and the same Relative z are fixed
before this finitely supported profile is formed. The result compares
only to its literal finite weighted output, independently of signed
balance, joint output, and arbitrary-arity comparisons. -/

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

def originalPrismNativeQuaternaryOutputProfile31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ q₄ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (i j l m s : Bool) (t : k)
    (a : (M.reduced (time m t) (time s t)).X q₁)
    (c : (M.reduced (time l t) (time m t)).X q₂)
    (e : (M.reduced (time j t) (time l t)).X q₃)
    (h : (M.reduced (time i t) (time j t)).X q₄) :
    OriginalPrismCoeffProfile31 (fun r => originalPrismNativeQuaternaryCoeff31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h) := by
  let C := M.reduced (time i t) (time s t)
  let n := p + q₁ + q₂ + q₃ + q₄ - 3
  let U : ℕ → C.X n := fun r => originalPrismNativeQuaternaryCoeff31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
  have hU : ∃ K : ℕ, ∀ r ≥ K, U r = 0 :=
    originalPrismNativeQuaternaryCoeff_finite31 M ad p q₁ q₂ q₃ q₄ z i j l m s t a c e h
  let K := hU.choose
  let P : ℕ →₀ C.X n := Finsupp.onFinset (Finset.range K) U (by
    intro r hr
    exact Finset.mem_range.mpr (lt_of_not_ge fun hkr => hr (hU.choose_spec r hkr)))
  exact ⟨K, P, fun _ => rfl, hU.choose_spec⟩

theorem originalPrismNativeQuaternaryOutputProfile_valueRange31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ q₄ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (i j l m s : Bool) (t : k)
    (a : (M.reduced (time m t) (time s t)).X q₁)
    (c : (M.reduced (time l t) (time m t)).X q₂)
    (e : (M.reduced (time j t) (time l t)).X q₃)
    (h : (M.reduced (time i t) (time j t)).X q₄) :
    let P := originalPrismNativeQuaternaryOutputProfile31 M ad p q₁ q₂ q₃ q₄ z i j l m s t a c e h
    ∀ N ≥ P.bound, _root_.HigherReconstruction.Characteristic.Polynomial.value t P.poly =
      ∑ r ∈ Finset.range N, t ^ r • originalPrismNativeQuaternaryCoeff31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h := by
  intro P N hN
  let C := M.reduced (time i t) (time s t)
  let n := p + q₁ + q₂ + q₃ + q₄ - 3
  calc
    _ = ∑ r ∈ Finset.range N, t ^ r • P.poly r :=
      _root_.HigherReconstruction.Characteristic.Polynomial.value_range t P.poly N
        (fun r hr => P.tail r (hN.trans hr))
    _ = _ := Finset.sum_congr rfl (fun r _ => congrArg (fun y : C.X n => t ^ r • y) (P.read r))

#print axioms originalPrismNativeQuaternaryOutputProfile31
#print axioms originalPrismNativeQuaternaryOutputProfile_valueRange31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
