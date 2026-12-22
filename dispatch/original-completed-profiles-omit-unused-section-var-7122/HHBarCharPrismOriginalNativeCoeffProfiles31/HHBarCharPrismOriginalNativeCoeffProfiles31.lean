import HigherReconstruction.HHBarCharPrismOriginalNativeBinaryOutputSupport31
import HigherReconstruction.HHBarCharPrismOriginalNativeSingletonCoeff31
import HigherReconstruction.HHBarCharPolynomial

/-! The actual fixed native input tuples have genuine finitely supported
coefficient profiles. The evaluation used below is the existing
Characteristic.Polynomial.value on those original profiles. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism
open scoped BigOperators

universe u v w
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

structure OriginalPrismCoeffProfile31 {A : Type w} [Zero A] (U : ℕ → A) where
  bound : ℕ
  poly : ℕ →₀ A
  read : ∀ r, poly r = U r
  tail : ∀ r ≥ bound, poly r = 0

private def originalPrismCoeffProfileOfFinite31
    {A : Type w} [Zero A] (U : ℕ → A)
    (hU : ∃ K : ℕ, ∀ r ≥ K, U r = 0) : OriginalPrismCoeffProfile31 U := by
  let K := hU.choose
  let P : ℕ →₀ A := Finsupp.onFinset (Finset.range K) U (by
    intro r hr
    exact Finset.mem_range.mpr (lt_of_not_ge fun hkr => hr (hU.choose_spec r hkr)))
  exact ⟨K, P, (fun _ => rfl), hU.choose_spec⟩

def originalPrismNativeBinaryProfile31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (i j l : Bool) (t : k)
    (a : (M.reduced (time j t) (time l t)).X q₁)
    (c : (M.reduced (time i t) (time j t)).X q₂) :
    OriginalPrismCoeffProfile31 (fun r => originalPrismNativeBinaryCoeff31 M ad p q₁ q₂ z r i j l t a c) :=
  originalPrismCoeffProfileOfFinite31 _
    (originalPrismNativeBinaryCoeff_finite31 M ad p q₁ q₂ z i j l t a c)

def originalPrismNativeSingletonProfile31 (M : Omission T b) (ad : Adapted T b)
    (p q : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (i j : Bool) (t : k) (a : (M.reduced (time i t) (time j t)).X q) :
    OriginalPrismCoeffProfile31 (fun r => originalPrismSingletonNativeCoeff31 M ad p q z r i j t a) := by
  let U : ℕ → (M.reduced (time i t) (time j t)).X (p + q) := fun r =>
    originalPrismSingletonNativeCoeff31 M ad p q z r i j t a
  apply originalPrismCoeffProfileOfFinite31 U
  obtain ⟨K, hK⟩ := z.finite j [(MatrixBar.encode a, i)]
  refine ⟨K, ?_⟩
  intro r hr
  apply Subtype.ext
  change (originalPrismSingletonNativeCoeff31 M ad p q z r i j t a).val = (0 : ordinary k I)
  rw [originalPrismSingletonNativeCoeff_value31, hK r hr, map_zero]

omit [CharZero k] in
private theorem originalPrismCoeffProfile_valueRange31 {A : Type w} [AddCommGroup A]
    [Module k A] {U : ℕ → A} (P : OriginalPrismCoeffProfile31 U)
    (t : k) (N : ℕ) (hN : P.bound ≤ N) :
    _root_.HigherReconstruction.Characteristic.Polynomial.value t P.poly = ∑ r ∈ Finset.range N, t ^ r • U r := by
  calc
    _ = ∑ r ∈ Finset.range N, t ^ r • P.poly r :=
      _root_.HigherReconstruction.Characteristic.Polynomial.value_range t P.poly N
        (fun r hr => P.tail r (hN.trans hr))
    _ = _ := Finset.sum_congr rfl (fun r _ => congrArg (fun y : A => t ^ r • y) (P.read r))

theorem originalPrismNativeBinaryProfile_value31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (i j l : Bool) (t : k)
    (a : (M.reduced (time j t) (time l t)).X q₁)
    (c : (M.reduced (time i t) (time j t)).X q₂) :
    let P := originalPrismNativeBinaryProfile31 M ad p q₁ q₂ z i j l t a c
    ∀ N ≥ P.bound, _root_.HigherReconstruction.Characteristic.Polynomial.value t P.poly =
      originalPrismNativeBinaryWeighted31 M ad p q₁ q₂ z N i j l t a c := by
  intro P N hN
  exact originalPrismCoeffProfile_valueRange31 P t N hN

theorem originalPrismNativeProfile_valueVal31 (M : Omission T b)
    (q : ℤ) (i j : Bool) (t : k)
    {U : ℕ → (M.reduced (time i t) (time j t)).X q} (P : OriginalPrismCoeffProfile31 U)
    (N : ℕ) (hN : P.bound ≤ N) :
    (_root_.HigherReconstruction.Characteristic.Polynomial.value t P.poly).val = ∑ r ∈ Finset.range N, t ^ r • (U r).val := by
  let L : (M.reduced (time i t) (time j t)).X q →ₗ[k] ordinary k I := (space k T q).subtype
  change L (_root_.HigherReconstruction.Characteristic.Polynomial.value t P.poly) = _
  rw [originalPrismCoeffProfile_valueRange31 P t N hN, map_sum]
  exact Finset.sum_congr rfl (fun r _ => L.map_smul (t ^ r) (U r))

#print axioms originalPrismNativeBinaryProfile31
#print axioms originalPrismNativeSingletonProfile31
#print axioms originalPrismNativeBinaryProfile_value31
#print axioms originalPrismNativeProfile_valueVal31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
