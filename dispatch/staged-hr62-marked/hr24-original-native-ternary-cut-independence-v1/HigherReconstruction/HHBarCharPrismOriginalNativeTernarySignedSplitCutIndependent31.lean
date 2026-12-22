import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryAtCutoff31
import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryOutputSupport31

/-! The exact same fixed native ternary output and signed aggregate are
independent of the two admissible finite cuts. Keep the actual endpoint
support and the additional lag step. Nothing uniform in the input. -/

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

theorem originalPrismNativeTernarySignedSplit_cutIndependent31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    let C := M.reduced (time i t) (time m t)
    let n := p + q₁ + q₂ + q₃ - 2
    let A := fun r => (originalPrismNativeTernaryFront31 M ad p q₁ q₂ q₃ z r i j l m t a c e).val
    let B := fun r => (originalPrismNativeTernaryBack31 M ad p q₁ q₂ q₃ z r i j l m t a c e).val
    let U := fun N => originalPrismNativeTernaryWeighted31 M ad p q₁ q₂ q₃ z N i j l m t a c e
    let Q := fun r => originalPrismNativeTernaryBalanceRowValue31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e
    let S := fun N => ∑ r ∈ Finset.range N, t ^ r • Q r
    ∃ K : ℕ, (∀ r ≥ K, A r = 0 ∧ B r = 0) ∧
      ∀ N₁ N₂ : ℕ, K + 1 ≤ N₁ → K + 1 ≤ N₂ →
        U N₁ = U N₂ ∧ S N₁ = S N₂ ∧ (C.d n (U N₁)).val = S N₂ := by
  intro M C n A B U Q S
  have hOut : ∃ K : ℕ, ∀ N ≥ K, U N = U K :=
    originalPrismNativeTernaryWeighted_stable31 M ad p q₁ q₂ q₃ z i j l m t a c e
  have hBalance : ∃ K : ℕ, (∀ r ≥ K, A r = 0 ∧ B r = 0) ∧
      ∀ N ≥ K + 1, (C.d n (U N)).val = S N :=
    originalPrismNativeTernary_atCutoff31 ad hx hw p q₁ q₂ q₃ z i j l m t a c e
  obtain ⟨K₀, hK₀⟩ := hOut
  obtain ⟨K₁, hEnds, hK₁⟩ := hBalance
  let K := max K₀ K₁
  have h₀ : K₀ ≤ K := Nat.le_max_left K₀ K₁
  have h₁ : K₁ ≤ K := Nat.le_max_right K₀ K₁
  refine ⟨K, fun r hr => hEnds r (h₁.trans hr), ?_⟩
  intro N₁ N₂ hN₁ hN₂
  have hU₁ : U N₁ = U K₀ := hK₀ N₁ (h₀.trans ((Nat.le_succ K).trans hN₁))
  have hU₂ : U N₂ = U K₀ := hK₀ N₂ (h₀.trans ((Nat.le_succ K).trans hN₂))
  have hU : U N₁ = U N₂ := hU₁.trans hU₂.symm
  have hEqD : (C.d n (U N₁)).val = (C.d n (U N₂)).val :=
    congrArg (fun x : C.X n => (C.d n x).val) hU
  have hD₁ : (C.d n (U N₁)).val = S N₁ := hK₁ N₁ ((Nat.succ_le_succ h₁).trans hN₁)
  have hD₂ : (C.d n (U N₂)).val = S N₂ := hK₁ N₂ ((Nat.succ_le_succ h₁).trans hN₂)
  exact ⟨hU, hD₁.symm.trans (hEqD.trans hD₂), hEqD.trans hD₂⟩

#print axioms originalPrismNativeTernarySignedSplit_cutIndependent31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
