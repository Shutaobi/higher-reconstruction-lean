import HigherReconstruction.HHBarCharPrismOriginalNativeCoeffProfiles31
import HigherReconstruction.HHBarCharPrismOriginalNativeBinaryAtCutoff31
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The pointwise completed binary read uses the existing evaluation
on six exact, finitely supported native profiles; no cutoff appears
in the statement. In the proof one common cutoff is taken above all
six supports and the already verified one-step lag bound. -/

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

theorem originalPrismNativeBinaryCompleted31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (i j l : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time j t) (time l t)).X q₁)
    (c : ((deform ad hx hw).reduced (time i t) (time j t)).X q₂) :
    let M := deform ad hx hw
    let C := M.reduced (time i t) (time l t)
    let m := p + q₁ + q₂ - 1
    let σ := koszulSign k (p + 1)
    let τ := koszulSign k (q₁ - 1)
    let da := (M.reduced (time j t) (time l t)).d q₁ a
    let dc := (M.reduced (time i t) (time j t)).d q₂ c
    let mid := originalPrismNativeSignedMiddleProduct31 M q₁ q₂ i j l t a c
    let Pout := originalPrismNativeBinaryProfile31 M ad p q₁ q₂ z i j l t a c
    let Pleft := originalPrismNativeBinaryProfile31 M ad p (q₁ + 1) q₂ z i j l t da c
    let Pmid := originalPrismNativeSingletonProfile31 M ad p (q₁ + q₂) z i l t mid
    let Pright := originalPrismNativeBinaryProfile31 M ad p q₁ (q₂ + 1) z i j l t a dc
    let Pfront := originalPrismNativeSingletonProfile31 M ad p q₂ z i j t c
    let Pback := originalPrismNativeSingletonProfile31 M ad p q₁ z j l t a
    (C.d m (_root_.HigherReconstruction.Characteristic.Polynomial.value t Pout.poly)).val =
      -(σ • (_root_.HigherReconstruction.Characteristic.Polynomial.value t Pleft.poly).val) +
        σ • (_root_.HigherReconstruction.Characteristic.Polynomial.value t Pmid.poly).val -
        σ • (τ • (_root_.HigherReconstruction.Characteristic.Polynomial.value t Pright.poly).val) +
        σ • ((koszulSign k ((p + 1) * q₁) • a.val) * (_root_.HigherReconstruction.Characteristic.Polynomial.value t Pfront.poly).val) -
        (koszulSign k (p + q₁) • (_root_.HigherReconstruction.Characteristic.Polynomial.value t Pback.poly).val) * c.val := by
  intro M C m σ τ da dc mid Pout Pleft Pmid Pright Pfront Pback
  obtain ⟨Klag, hLag⟩ := originalPrismNativeBinaryAtCutoff31 ad hx hw p q₁ q₂ z i j l t a c
  let Ksup := max (max Pout.bound Pleft.bound)
    (max (max Pmid.bound Pright.bound) (max Pfront.bound Pback.bound))
  let N := max Ksup (Klag + 1)
  have hSup : Ksup ≤ N := Nat.le_max_left _ _
  have hLagN : Klag + 1 ≤ N := Nat.le_max_right _ _
  have hOutLeft : max Pout.bound Pleft.bound ≤ N := (Nat.le_max_left _ _).trans hSup
  have hTail : max (max Pmid.bound Pright.bound) (max Pfront.bound Pback.bound) ≤ N :=
    (Nat.le_max_right _ _).trans hSup
  have hMidRight : max Pmid.bound Pright.bound ≤ N := (Nat.le_max_left _ _).trans hTail
  have hFrontBack : max Pfront.bound Pback.bound ≤ N := (Nat.le_max_right _ _).trans hTail
  have eo : _root_.HigherReconstruction.Characteristic.Polynomial.value t Pout.poly =
      originalPrismNativeBinaryWeighted31 M ad p q₁ q₂ z N i j l t a c :=
    originalPrismNativeBinaryProfile_value31 M ad p q₁ q₂ z i j l t a c N
      ((Nat.le_max_left _ _).trans hOutLeft)
  have el := originalPrismNativeProfile_valueVal31 M (p + (q₁ + 1) + q₂ - 1)
    i l t Pleft N ((Nat.le_max_right _ _).trans hOutLeft)
  have em := originalPrismNativeProfile_valueVal31 M (p + (q₁ + q₂))
    i l t Pmid N ((Nat.le_max_left _ _).trans hMidRight)
  have er := originalPrismNativeProfile_valueVal31 M (p + q₁ + (q₂ + 1) - 1)
    i l t Pright N ((Nat.le_max_right _ _).trans hMidRight)
  have ef := originalPrismNativeProfile_valueVal31 M (p + q₂)
    i j t Pfront N ((Nat.le_max_left _ _).trans hFrontBack)
  have eb := originalPrismNativeProfile_valueVal31 M (p + q₁)
    j l t Pback N ((Nat.le_max_right _ _).trans hFrontBack)
  let af := koszulSign k ((p + 1) * q₁) • a.val
  let β := koszulSign k (p + q₁)
  let Ufront (r : ℕ) : ordinary k I :=
    (originalPrismSingletonNativeCoeff31 M ad p q₂ z r i j t c).val
  let Uback (r : ℕ) : ordinary k I :=
    (originalPrismSingletonNativeCoeff31 M ad p q₁ z r j l t a).val
  have hFront : af * (_root_.HigherReconstruction.Characteristic.Polynomial.value t Pfront.poly).val =
      ∑ r ∈ Finset.range N, t ^ r • (af * Ufront r) := by
    rw [ef, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun r _ => mul_smul_comm (t ^ r) af (Ufront r))
  have hBack : (β • (_root_.HigherReconstruction.Characteristic.Polynomial.value t Pback.poly).val) * c.val =
      ∑ r ∈ Finset.range N, t ^ r • ((β • Uback r) * c.val) := by
    rw [eb, Finset.smul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    change (β • (t ^ r • Uback r)) * c.val = t ^ r • ((β • Uback r) * c.val)
    rw [smul_comm β (t ^ r) (Uback r), smul_mul_assoc]
  change (C.d m (_root_.HigherReconstruction.Characteristic.Polynomial.value t Pout.poly)).val =
      -(σ • (_root_.HigherReconstruction.Characteristic.Polynomial.value t Pleft.poly).val) +
        σ • (_root_.HigherReconstruction.Characteristic.Polynomial.value t Pmid.poly).val -
        σ • (τ • (_root_.HigherReconstruction.Characteristic.Polynomial.value t Pright.poly).val) +
        σ • (af * (_root_.HigherReconstruction.Characteristic.Polynomial.value t Pfront.poly).val) -
        (β • (_root_.HigherReconstruction.Characteristic.Polynomial.value t Pback.poly).val) * c.val
  rw [eo, el, em, er, hFront, hBack]
  exact hLag N hLagN

#print axioms originalPrismNativeBinaryCompleted31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
