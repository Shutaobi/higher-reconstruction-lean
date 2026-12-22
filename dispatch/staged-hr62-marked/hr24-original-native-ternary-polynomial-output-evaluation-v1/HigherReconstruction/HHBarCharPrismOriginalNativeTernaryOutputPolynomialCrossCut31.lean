import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryOutputProfile31
import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryOutputProfileValue31
import HigherReconstruction.HHBarCharPrismOriginalNativeTernarySignedSplitCutIndependent31

/-! Evaluate this one fixed native output profile and compare its
differential to the same original signed aggregate at another
admissible finite cut. Nothing here completes the signed tuple. -/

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

theorem originalPrismNativeTernaryOutputPolynomial_crossCut31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    let C := M.reduced (time i t) (time m t)
    let n := p + q₁ + q₂ + q₃ - 2
    let P := originalPrismNativeTernaryOutputProfile31 ad hx hw p q₁ q₂ q₃ z i j l m t a c e
    let U := _root_.HigherReconstruction.Characteristic.Polynomial.value t P.poly
    let R := fun r => originalPrismNativeTernaryBalanceRowValue31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e
    let S := fun N => ∑ r ∈ Finset.range N, t ^ r • R r
    ∃ K : ℕ, ∀ N ≥ K + 1, (C.d n U).val = S N := by
  intro M C n P U R S
  obtain ⟨K₀, _, hCross⟩ := originalPrismNativeTernarySignedSplit_cutIndependent31 ad hx hw p q₁ q₂ q₃ z i j l m t a c e
  let K := max K₀ P.bound
  let N₀ := K + 1
  have hBase : K₀ + 1 ≤ N₀ := Nat.succ_le_succ (Nat.le_max_left K₀ P.bound)
  have hBound : P.bound ≤ N₀ := (Nat.le_max_right K₀ P.bound).trans (Nat.le_succ K)
  have hAt : U = originalPrismNativeTernaryWeighted31 M ad p q₁ q₂ q₃ z N₀ i j l m t a c e :=
    originalPrismNativeTernaryProfile_valueWeighted31 ad hx hw p q₁ q₂ q₃ z i j l m t a c e P N₀ hBound
  refine ⟨K, ?_⟩
  intro N hN
  have hRead : (C.d n (originalPrismNativeTernaryWeighted31 M ad p q₁ q₂ q₃ z N₀ i j l m t a c e)).val = S N :=
    (hCross N₀ N hBase (hBase.trans hN)).2.2
  exact (congrArg (fun y : C.X n => (C.d n y).val) hAt).trans hRead

#print axioms originalPrismNativeTernaryOutputPolynomial_crossCut31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
