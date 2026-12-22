import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryOutputD31

/-! The finite sum of the original native ternary coefficient and its
output differential on the actual field fibre, in the same native Hom.
No cutoff, lag cancellation, or balance is used. -/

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

def originalPrismNativeTernaryWeighted31 (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (N : ℕ) (i j l m : Bool) (t : k)
    (a : (M.reduced (time l t) (time m t)).X q₁)
    (c : (M.reduced (time j t) (time l t)).X q₂)
    (e : (M.reduced (time i t) (time j t)).X q₃) :
    (M.reduced (time i t) (time m t)).X (p + q₁ + q₂ + q₃ - 2) :=
  ∑ r ∈ Finset.range N, t ^ r • originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r i j l m t a c e

theorem originalPrismNativeTernaryWeighted_outputD31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (N : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) :
    let M := deform ad hx hw
    let C := M.reduced (time i t) (time m t)
    let n := p + q₁ + q₂ + q₃ - 2
    let W := twistOdd ad hx hw
    let v := fun r => DiagonalBar.Prism.ev (z.co r) m
      [(MatrixBar.encode a, l), (MatrixBar.encode c, j), (MatrixBar.encode e, i)]
    (C.d n (originalPrismNativeTernaryWeighted31 M ad p q₁ q₂ q₃ z N i j l m t a c e)).val =
      decode k T (∑ r ∈ Finset.range N, t ^ r • ((source ad).d (v r) + t • W.shear m i (v r))) := by
  intro M C n W v
  let Y : ℕ → C.X n := fun r => originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r i j l m t a c e
  let Lin : C.X n →ₗ[k] ordinary k I := (space k T (n + 1)).subtype.comp (C.d n)
  let X (r : ℕ) : C.X n := t ^ r • Y r
  let H (r : ℕ) : MatrixBar.L k T := (source ad).d (v r) + t • W.shear m i (v r)
  change Lin (∑ r ∈ Finset.range N, X r) = decode k T (∑ r ∈ Finset.range N, t ^ r • H r)
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hR : Lin (Y r) = decode k T (H r) :=
    originalPrismNativeTernaryOutputD_value31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e
  calc
    _ = t ^ r • Lin (Y r) := Lin.map_smul (t ^ r) (Y r)
    _ = t ^ r • decode k T (H r) := congrArg (fun y : ordinary k I => t ^ r • y) hR
    _ = _ := ((decode k T).map_smul (t ^ r) (H r)).symm

#print axioms originalPrismNativeTernaryWeighted31
#print axioms originalPrismNativeTernaryWeighted_outputD31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
