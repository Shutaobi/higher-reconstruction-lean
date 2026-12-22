import HigherReconstruction.HHBarCharPrismOriginalNativeCoeffProfiles31
import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryOutputSupport31

/-! The actual finite coefficient profile of the same native fixed
ternary output. The field t, arrows and z are already fixed when this
profile is constructed. -/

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

def originalPrismNativeTernaryOutputProfile31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    OriginalPrismCoeffProfile31
      (fun r => originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r i j l m t a c e) := by
  intro M
  let C := M.reduced (time i t) (time m t)
  let n := p + q₁ + q₂ + q₃ - 2
  let U : ℕ → C.X n := fun r =>
    originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r i j l m t a c e
  have hU : ∃ K : ℕ, ∀ r ≥ K, U r = 0 :=
    originalPrismNativeTernaryCoeff_finite31 M ad p q₁ q₂ q₃ z i j l m t a c e
  let K := hU.choose
  let P : ℕ →₀ C.X n := Finsupp.onFinset (Finset.range K) U (by
    intro r hr
    exact Finset.mem_range.mpr (lt_of_not_ge fun hkr => hr (hU.choose_spec r hkr)))
  exact ⟨K, P, fun _ => rfl, hU.choose_spec⟩

#print axioms originalPrismNativeTernaryOutputProfile31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
