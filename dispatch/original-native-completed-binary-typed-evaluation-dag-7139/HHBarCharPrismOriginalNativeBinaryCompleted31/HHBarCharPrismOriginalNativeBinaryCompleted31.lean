import HigherReconstruction.HHBarCharPrismOriginalNativeProfileEndpointValues31
import HigherReconstruction.HHBarCharPrismOriginalNativeBinaryAtCutoff31

/-! Same pointwise completed binary comparison, with each polynomial
value elaborated separately in its actual native Hom. A single range
covers the six supports and the original one-step lag. -/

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
    (C.d m (originalPrismNativeBinaryValueAt31 M ad p q₁ q₂ z i j l t a c)).val =
      -(σ • (originalPrismNativeBinaryValueAt31 M ad p (q₁ + 1) q₂ z i j l t da c).val) +
        σ • (originalPrismNativeSingletonValueAt31 M ad p (q₁ + q₂) z i l t mid).val -
        σ • (τ • (originalPrismNativeBinaryValueAt31 M ad p q₁ (q₂ + 1) z i j l t a dc).val) +
        σ • ((koszulSign k ((p + 1) * q₁) • a.val) *
          (originalPrismNativeSingletonValueAt31 M ad p q₂ z i j t c).val) -
        (koszulSign k (p + q₁) • (originalPrismNativeSingletonValueAt31 M ad p q₁ z j l t a).val) * c.val := by
  intro M C m σ τ da dc mid
  obtain ⟨Klag, hLag⟩ := originalPrismNativeBinaryAtCutoff31 ad hx hw p q₁ q₂ z i j l t a c
  let b₀ := (originalPrismNativeBinaryProfile31 M ad p q₁ q₂ z i j l t a c).bound
  let b₁ := (originalPrismNativeBinaryProfile31 M ad p (q₁ + 1) q₂ z i j l t da c).bound
  let b₂ := (originalPrismNativeSingletonProfile31 M ad p (q₁ + q₂) z i l t mid).bound
  let b₃ := (originalPrismNativeBinaryProfile31 M ad p q₁ (q₂ + 1) z i j l t a dc).bound
  let b₄ := (originalPrismNativeSingletonProfile31 M ad p q₂ z i j t c).bound
  let b₅ := (originalPrismNativeSingletonProfile31 M ad p q₁ z j l t a).bound
  let Ksup := max (max b₀ b₁) (max (max b₂ b₃) (max b₄ b₅))
  let N := max Ksup (Klag + 1)
  have hSup : Ksup ≤ N := Nat.le_max_left _ _
  have hLagN : Klag + 1 ≤ N := Nat.le_max_right _ _
  have h01 : max b₀ b₁ ≤ N := (Nat.le_max_left _ _).trans hSup
  have hTail : max (max b₂ b₃) (max b₄ b₅) ≤ N := (Nat.le_max_right _ _).trans hSup
  have h23 : max b₂ b₃ ≤ N := (Nat.le_max_left _ _).trans hTail
  have h45 : max b₄ b₅ ≤ N := (Nat.le_max_right _ _).trans hTail
  let af := koszulSign k ((p + 1) * q₁) • a.val
  let β := koszulSign k (p + q₁)
  let O : C.X m := originalPrismNativeBinaryValueAt31 M ad p q₁ q₂ z i j l t a c
  let ON : C.X m := originalPrismNativeBinaryWeighted31 M ad p q₁ q₂ z N i j l t a c
  let L : ordinary k I := (originalPrismNativeBinaryValueAt31 M ad p (q₁ + 1) q₂ z i j l t da c).val
  let U : ordinary k I := (originalPrismNativeSingletonValueAt31 M ad p (q₁ + q₂) z i l t mid).val
  let R : ordinary k I := (originalPrismNativeBinaryValueAt31 M ad p q₁ (q₂ + 1) z i j l t a dc).val
  let F : ordinary k I := af * (originalPrismNativeSingletonValueAt31 M ad p q₂ z i j t c).val
  let B : ordinary k I := (β • (originalPrismNativeSingletonValueAt31 M ad p q₁ z j l t a).val) * c.val
  let LN : ordinary k I := ∑ r ∈ Finset.range N, t ^ r •
    (originalPrismNativeBinaryCoeff31 M ad p (q₁ + 1) q₂ z r i j l t da c).val
  let UN : ordinary k I := ∑ r ∈ Finset.range N, t ^ r •
    (originalPrismSingletonNativeCoeff31 M ad p (q₁ + q₂) z r i l t mid).val
  let RN : ordinary k I := ∑ r ∈ Finset.range N, t ^ r •
    (originalPrismNativeBinaryCoeff31 M ad p q₁ (q₂ + 1) z r i j l t a dc).val
  let FN : ordinary k I := ∑ r ∈ Finset.range N, t ^ r •
    (af * (originalPrismSingletonNativeCoeff31 M ad p q₂ z r i j t c).val)
  let BN : ordinary k I := ∑ r ∈ Finset.range N, t ^ r •
    ((β • (originalPrismSingletonNativeCoeff31 M ad p q₁ z r j l t a).val) * c.val)
  let combine (u v w f b : ordinary k I) : ordinary k I :=
    -(σ • u) + σ • v - σ • (τ • w) + σ • f - b
  have heO : O = ON :=
    originalPrismNativeBinaryValueAt_range31 M ad p q₁ q₂ z i j l t a c N
      ((Nat.le_max_left _ _).trans h01)
  have heL : L = LN :=
    originalPrismNativeBinaryValueAt_valRange31 M ad p (q₁ + 1) q₂ z i j l t da c N
      ((Nat.le_max_right _ _).trans h01)
  have heU : U = UN :=
    originalPrismNativeSingletonValueAt_valRange31 M ad p (q₁ + q₂) z i l t mid N
      ((Nat.le_max_left _ _).trans h23)
  have heR : R = RN :=
    originalPrismNativeBinaryValueAt_valRange31 M ad p q₁ (q₂ + 1) z i j l t a dc N
      ((Nat.le_max_right _ _).trans h23)
  have heF : F = FN :=
    originalPrismNativeSingletonValueAt_leftMulRange31 M ad p q₂ z i j t c af N
      ((Nat.le_max_left _ _).trans h45)
  have heB : B = BN :=
    originalPrismNativeSingletonValueAt_rightMulRange31 M ad p q₁ z j l t a β c.val N
      ((Nat.le_max_right _ _).trans h45)
  have hAssemble : combine L U R F B = combine LN UN RN FN BN := by
    rw [heL, heU, heR, heF, heB]
  have hFinite : (C.d m ON).val = combine LN UN RN FN BN := hLag N hLagN
  change (C.d m O).val = combine L U R F B
  exact (congrArg (fun v : C.X m => (C.d m v).val) heO).trans (hFinite.trans hAssemble.symm)

#print axioms originalPrismNativeBinaryCompleted31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
