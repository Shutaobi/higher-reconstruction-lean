import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryAtCutoff31
import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryOutputSupport31

/-! Cross-cut stability of the actual original native output and signed
aggregate on one given quadruple. Keep both θ endpoints and lag bound
from the same finite balance. -/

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

theorem originalPrismNativeQuaternarySignedSplit_cutIndependent31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ q₄ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (i j l m s : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time m t) (time s t)).X q₁)
    (c : ((deform ad hx hw).reduced (time l t) (time m t)).X q₂)
    (e : ((deform ad hx hw).reduced (time j t) (time l t)).X q₃)
    (h : ((deform ad hx hw).reduced (time i t) (time j t)).X q₄) :
    let M := deform ad hx hw
    let C := M.reduced (time i t) (time s t)
    let n := p + q₁ + q₂ + q₃ + q₄ - 3
    let A := fun r => (originalPrismNativeQuaternaryFront31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h).val
    let B := fun r => (originalPrismNativeQuaternaryBack31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h).val
    let U := fun N => originalPrismNativeQuaternaryWeighted31 M ad p q₁ q₂ q₃ q₄ z N i j l m s t a c e h
    let Q := fun r => originalPrismNativeQuaternaryBalanceRowValue31 ad hx hw p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
    let S := fun N => ∑ r ∈ Finset.range N, t ^ r • Q r
    ∃ K : ℕ, (∀ r ≥ K, A r = 0 ∧ B r = 0) ∧
      ∀ N₁ N₂ : ℕ, K + 1 ≤ N₁ → K + 1 ≤ N₂ →
        U N₁ = U N₂ ∧ S N₁ = S N₂ ∧ (C.d n (U N₁)).val = S N₂ := by
  intro M C n A B U Q S
  have hOut : ∃ K : ℕ, ∀ N₁ N₂ : ℕ, K ≤ N₁ → K ≤ N₂ → U N₁ = U N₂ :=
    originalPrismNativeQuaternaryWeighted_cutIndependent31 M ad p q₁ q₂ q₃ q₄ z i j l m s t a c e h
  have hBalance : ∃ K : ℕ, (∀ r ≥ K, A r = 0 ∧ B r = 0) ∧
      ∀ N ≥ K + 1, (C.d n (U N)).val = S N :=
    originalPrismNativeQuaternary_atCutoff31 ad hx hw p q₁ q₂ q₃ q₄ z i j l m s t a c e h
  obtain ⟨K₀, hK₀⟩ := hOut
  obtain ⟨K₁, hEnds, hK₁⟩ := hBalance
  let K := max K₀ K₁
  have h₀ : K₀ ≤ K := Nat.le_max_left K₀ K₁
  have h₁ : K₁ ≤ K := Nat.le_max_right K₀ K₁
  refine ⟨K, fun r hr => hEnds r (h₁.trans hr), ?_⟩
  intro N₁ N₂ hN₁ hN₂
  have hU : U N₁ = U N₂ := hK₀ N₁ N₂
    (h₀.trans ((Nat.le_succ K).trans hN₁)) (h₀.trans ((Nat.le_succ K).trans hN₂))
  have hEqD : (C.d n (U N₁)).val = (C.d n (U N₂)).val :=
    congrArg (fun u : C.X n => (C.d n u).val) hU
  have hD₁ : (C.d n (U N₁)).val = S N₁ := hK₁ N₁ ((Nat.succ_le_succ h₁).trans hN₁)
  have hD₂ : (C.d n (U N₂)).val = S N₂ := hK₁ N₂ ((Nat.succ_le_succ h₁).trans hN₂)
  exact ⟨hU, hD₁.symm.trans (hEqD.trans hD₂), hEqD.trans hD₂⟩

#print axioms originalPrismNativeQuaternarySignedSplit_cutIndependent31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
