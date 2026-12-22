import HigherReconstruction.HHBarCharPrismOriginalNativeBinaryOutputSupport31
import HigherReconstruction.HHBarCharPrismOriginalNativeSignedMiddleEncode31
import HigherReconstruction.HHBarCharPrismOriginalNativeSingletonCoeff31
import HigherReconstruction.HHBarCharPolynomial

/-! Independently of the binary balance equation, the actual native
output and each of its five terms stabilize at one cutoff for this
fixed original tuple. The two shifted inputs and the middle stabilize
in their own original native Hom degrees, before taking values. We use
the existing frozen vector-valued polynomial range theorem. -/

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

private theorem originalPrismNativeSingletonCoeff_fixedSupport31
    (M : Omission T b) (ad : Adapted T b) (p q : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (i j : Bool) (t : k) (x : (M.reduced (time i t) (time j t)).X q) :
    ∃ K : ℕ, ∀ r ≥ K, originalPrismSingletonNativeCoeff31 M ad p q z r i j t x = 0 := by
  obtain ⟨K, hK⟩ := z.finite j [(MatrixBar.encode x, i)]
  refine ⟨K, ?_⟩
  intro r hr
  apply Subtype.ext
  change (originalPrismSingletonNativeCoeff31 M ad p q z r i j t x).val = (0 : ordinary k I)
  rw [originalPrismSingletonNativeCoeff_value31, hK r hr, map_zero]

theorem originalPrismNativeBinaryFiveTerms_stable31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (i j l : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time j t) (time l t)).X q₁)
    (c : ((deform ad hx hw).reduced (time i t) (time j t)).X q₂) :
    let M := deform ad hx hw
    let C := M.reduced (time i t) (time l t)
    let da := (M.reduced (time j t) (time l t)).d q₁ a
    let dc := (M.reduced (time i t) (time j t)).d q₂ c
    let mid := originalPrismNativeSignedMiddleProduct31 M q₁ q₂ i j l t a c
    let L₁ : ℕ → C.X (p + (q₁ + 1) + q₂ - 1) := fun r =>
      originalPrismNativeBinaryCoeff31 M ad p (q₁ + 1) q₂ z r i j l t da c
    let V₁ : ℕ → C.X (p + (q₁ + q₂)) := fun r =>
      originalPrismSingletonNativeCoeff31 M ad p (q₁ + q₂) z r i l t mid
    let L₂ : ℕ → C.X (p + q₁ + (q₂ + 1) - 1) := fun r =>
      originalPrismNativeBinaryCoeff31 M ad p q₁ (q₂ + 1) z r i j l t a dc
    let F (r : ℕ) : ordinary k I := (koszulSign k ((p + 1) * q₁) • a.val) *
      (originalPrismSingletonNativeCoeff31 M ad p q₂ z r i j t c).val
    let B (r : ℕ) : ordinary k I := (koszulSign k (p + q₁) •
      (originalPrismSingletonNativeCoeff31 M ad p q₁ z r j l t a).val) * c.val
    ∃ K : ℕ, ∀ N ≥ K,
      originalPrismNativeBinaryWeighted31 M ad p q₁ q₂ z N i j l t a c =
          originalPrismNativeBinaryWeighted31 M ad p q₁ q₂ z K i j l t a c ∧
      (∑ r ∈ Finset.range N, t ^ r • L₁ r) = (∑ r ∈ Finset.range K, t ^ r • L₁ r) ∧
      (∑ r ∈ Finset.range N, t ^ r • V₁ r) = (∑ r ∈ Finset.range K, t ^ r • V₁ r) ∧
      (∑ r ∈ Finset.range N, t ^ r • L₂ r) = (∑ r ∈ Finset.range K, t ^ r • L₂ r) ∧
      (∑ r ∈ Finset.range N, t ^ r • F r) = (∑ r ∈ Finset.range K, t ^ r • F r) ∧
      (∑ r ∈ Finset.range N, t ^ r • B r) = (∑ r ∈ Finset.range K, t ^ r • B r) := by
  intro M C da dc mid L₁ V₁ L₂ F B
  obtain ⟨n₀, h₀⟩ := originalPrismNativeBinaryCoeff_finite31 M ad p q₁ q₂ z i j l t a c
  obtain ⟨n₁, h₁⟩ := originalPrismNativeBinaryCoeff_finite31 M ad p (q₁ + 1) q₂ z i j l t da c
  obtain ⟨n₂, h₂⟩ := originalPrismNativeSingletonCoeff_fixedSupport31 M ad p (q₁ + q₂) z i l t mid
  obtain ⟨n₃, h₃⟩ := originalPrismNativeBinaryCoeff_finite31 M ad p q₁ (q₂ + 1) z i j l t a dc
  obtain ⟨n₄, h₄⟩ := originalPrismNativeSingletonCoeff_fixedSupport31 M ad p q₂ z i j t c
  obtain ⟨n₅, h₅⟩ := originalPrismNativeSingletonCoeff_fixedSupport31 M ad p q₁ z j l t a
  let K := max (max n₀ n₁) (max (max n₂ n₃) (max n₄ n₅))
  have b01 : max n₀ n₁ ≤ K := Nat.le_max_left _ _
  have bTail : max (max n₂ n₃) (max n₄ n₅) ≤ K := Nat.le_max_right _ _
  have b23 : max n₂ n₃ ≤ K := (Nat.le_max_left _ _).trans bTail
  have b45 : max n₄ n₅ ≤ K := (Nat.le_max_right _ _).trans bTail
  have hF (r : ℕ) (hr : K ≤ r) : F r = 0 := by
    have hval : (originalPrismSingletonNativeCoeff31 M ad p q₂ z r i j t c).val =
        (0 : ordinary k I) :=
      congrArg (fun y : (M.reduced (time i t) (time j t)).X (p + q₂) => y.val)
        (h₄ r (((Nat.le_max_left _ _).trans b45).trans hr))
    change (koszulSign k ((p + 1) * q₁) • a.val) *
        (originalPrismSingletonNativeCoeff31 M ad p q₂ z r i j t c).val = 0
    rw [hval, mul_zero]
  have hB (r : ℕ) (hr : K ≤ r) : B r = 0 := by
    have hval : (originalPrismSingletonNativeCoeff31 M ad p q₁ z r j l t a).val =
        (0 : ordinary k I) :=
      congrArg (fun y : (M.reduced (time j t) (time l t)).X (p + q₁) => y.val)
        (h₅ r (((Nat.le_max_right _ _).trans b45).trans hr))
    change (koszulSign k (p + q₁) •
        (originalPrismSingletonNativeCoeff31 M ad p q₁ z r j l t a).val) * c.val = 0
    rw [hval, smul_zero, zero_mul]
  refine ⟨K, ?_⟩
  intro N hN
  have hStable {A : Type (max u v)} [AddCommGroup A] [Module k A]
      (U : ℕ → A) (hU : ∀ r ≥ K, U r = 0) :
      (∑ r ∈ Finset.range N, t ^ r • U r) = (∑ r ∈ Finset.range K, t ^ r • U r) := by
    let E : ℕ →₀ A := Finsupp.onFinset (Finset.range K) U (by
      intro r hr
      exact Finset.mem_range.mpr (lt_of_not_ge fun hkr => hr (hU r hkr)))
    have hEK (r : ℕ) (hr : K ≤ r) : E r = 0 := hU r hr
    calc
      _ = _root_.HigherReconstruction.Characteristic.Polynomial.value t E :=
        (_root_.HigherReconstruction.Characteristic.Polynomial.value_range t E N
          (fun r hr => hEK r (hN.trans hr))).symm
      _ = _ := _root_.HigherReconstruction.Characteristic.Polynomial.value_range t E K hEK
  let U₀ : ℕ → C.X (p + q₁ + q₂ - 1) := fun r =>
    originalPrismNativeBinaryCoeff31 M ad p q₁ q₂ z r i j l t a c
  have hOut : originalPrismNativeBinaryWeighted31 M ad p q₁ q₂ z N i j l t a c =
      originalPrismNativeBinaryWeighted31 M ad p q₁ q₂ z K i j l t a c :=
    hStable U₀ (fun r hr => h₀ r (((Nat.le_max_left _ _).trans b01).trans hr))
  exact ⟨hOut,
    hStable L₁ (fun r hr => h₁ r (((Nat.le_max_right _ _).trans b01).trans hr)),
    hStable V₁ (fun r hr => h₂ r (((Nat.le_max_left _ _).trans b23).trans hr)),
    hStable L₂ (fun r hr => h₃ r (((Nat.le_max_right _ _).trans b23).trans hr)),
    hStable F hF, hStable B hB⟩

#print axioms originalPrismNativeBinaryFiveTerms_stable31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
