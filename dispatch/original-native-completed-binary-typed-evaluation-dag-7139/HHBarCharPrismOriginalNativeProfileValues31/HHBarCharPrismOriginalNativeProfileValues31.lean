import HigherReconstruction.HHBarCharPrismOriginalNativeCoeffProfiles31

/-! Typed actual values of one native profile at a time. Each result
is literally the frozen vector-valued polynomial evaluation in its
specified original native Hom. -/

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

def originalPrismNativeBinaryValueAt31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (i j l : Bool) (t : k)
    (a : (M.reduced (time j t) (time l t)).X q₁)
    (c : (M.reduced (time i t) (time j t)).X q₂) :
    (M.reduced (time i t) (time l t)).X (p + q₁ + q₂ - 1) :=
  _root_.HigherReconstruction.Characteristic.Polynomial.value (V := (M.reduced (time i t) (time l t)).X (p + q₁ + q₂ - 1)) t
    (originalPrismNativeBinaryProfile31 M ad p q₁ q₂ z i j l t a c).poly

def originalPrismNativeSingletonValueAt31 (M : Omission T b) (ad : Adapted T b)
    (p q : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (i j : Bool) (t : k) (a : (M.reduced (time i t) (time j t)).X q) :
    (M.reduced (time i t) (time j t)).X (p + q) :=
  _root_.HigherReconstruction.Characteristic.Polynomial.value (V := (M.reduced (time i t) (time j t)).X (p + q)) t
    (originalPrismNativeSingletonProfile31 M ad p q z i j t a).poly

theorem originalPrismNativeBinaryValueAt_range31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (i j l : Bool) (t : k)
    (a : (M.reduced (time j t) (time l t)).X q₁)
    (c : (M.reduced (time i t) (time j t)).X q₂)
    (N : ℕ) (hN : (originalPrismNativeBinaryProfile31 M ad p q₁ q₂ z i j l t a c).bound ≤ N) :
    originalPrismNativeBinaryValueAt31 M ad p q₁ q₂ z i j l t a c =
      originalPrismNativeBinaryWeighted31 M ad p q₁ q₂ z N i j l t a c :=
  originalPrismNativeBinaryProfile_value31 M ad p q₁ q₂ z i j l t a c N hN

theorem originalPrismNativeBinaryValueAt_valRange31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (i j l : Bool) (t : k)
    (a : (M.reduced (time j t) (time l t)).X q₁)
    (c : (M.reduced (time i t) (time j t)).X q₂)
    (N : ℕ) (hN : (originalPrismNativeBinaryProfile31 M ad p q₁ q₂ z i j l t a c).bound ≤ N) :
    (originalPrismNativeBinaryValueAt31 M ad p q₁ q₂ z i j l t a c).val =
      ∑ r ∈ Finset.range N, t ^ r • (originalPrismNativeBinaryCoeff31 M ad p q₁ q₂ z r i j l t a c).val :=
  originalPrismNativeProfile_valueVal31 M (p + q₁ + q₂ - 1) i l t
    (originalPrismNativeBinaryProfile31 M ad p q₁ q₂ z i j l t a c) N hN

theorem originalPrismNativeSingletonValueAt_valRange31 (M : Omission T b) (ad : Adapted T b)
    (p q : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (i j : Bool) (t : k) (a : (M.reduced (time i t) (time j t)).X q)
    (N : ℕ) (hN : (originalPrismNativeSingletonProfile31 M ad p q z i j t a).bound ≤ N) :
    (originalPrismNativeSingletonValueAt31 M ad p q z i j t a).val =
      ∑ r ∈ Finset.range N, t ^ r • (originalPrismSingletonNativeCoeff31 M ad p q z r i j t a).val :=
  originalPrismNativeProfile_valueVal31 M (p + q) i j t
    (originalPrismNativeSingletonProfile31 M ad p q z i j t a) N hN

#print axioms originalPrismNativeBinaryValueAt31
#print axioms originalPrismNativeSingletonValueAt31
#print axioms originalPrismNativeBinaryValueAt_range31
#print axioms originalPrismNativeBinaryValueAt_valRange31
#print axioms originalPrismNativeSingletonValueAt_valRange31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
