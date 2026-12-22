import HigherReconstruction.HHBarCharPrismOriginalNativeTernarySignedCoefficient31
import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryWeightedOutput31

/-! Weight the original native coefficient identity for any finite N.
The original shifted and previous terms are still separate. The actual
weighted-output differential of the same fixed native tuple is used. -/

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

def originalPrismNativeTernaryBalanceRowValue31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time l t) (time m t)).X q₁)
    (c : ((deform ad hx hw).reduced (time j t) (time l t)).X q₂)
    (e : ((deform ad hx hw).reduced (time i t) (time j t)).X q₃) : ordinary k I :=
  let M := deform ad hx hw
  let σ := koszulSign k (p + 1)
  σ • originalPrismNativeTernaryInputRowValue31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e +
    σ • (originalPrismNativeTernaryFront31 M ad p q₁ q₂ q₃ z r i j l m t a c e).val -
    (originalPrismNativeTernaryBack31 M ad p q₁ q₂ q₃ z r i j l m t a c e).val

theorem originalPrismNativeTernaryWeighted_lagBalance31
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
    let w : DiagonalBar.Prism.Path k (Index k T) := [(MatrixBar.encode a, l), (MatrixBar.encode c, j), (MatrixBar.encode e, i)]
    let f := fun s => DiagonalBar.Prism.shifted W p (z.co s) m w
    let Q := fun r => originalPrismNativeTernaryBalanceRowValue31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e
    (C.d n (originalPrismNativeTernaryWeighted31 M ad p q₁ q₂ q₃ z N i j l m t a c e)).val =
      (∑ r ∈ Finset.range N, t ^ r • Q r) -
        (∑ r ∈ Finset.range N, t ^ r • decode k T (DiagonalBar.Prism.previous f r)) +
        t • (∑ r ∈ Finset.range N, t ^ r • decode k T (f r)) := by
  intro M C n W w f Q
  let v (r : ℕ) := DiagonalBar.Prism.ev (z.co r) m w
  let O (r : ℕ) := (source ad).d (v r) + t • W.shear m i (v r)
  let U (r : ℕ) := originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r i j l m t a c e
  have hO (r : ℕ) : (C.d n (U r)).val = decode k T (O r) :=
    originalPrismNativeTernaryOutputD_value31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e
  have hRow (r : ℕ) : (C.d n (U r)).val =
      Q r - decode k T (DiagonalBar.Prism.previous f r) + t • decode k T (f r) :=
    originalPrismNativeTernarySignedCoefficient31 ad hx hw p q₁ q₂ q₃ z r i j l m t a c e
  have hComm : (∑ r ∈ Finset.range N, t ^ r • (t • decode k T (f r))) =
      t • (∑ r ∈ Finset.range N, t ^ r • decode k T (f r)) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun r _ => smul_comm (t ^ r) t (decode k T (f r)))
  calc
    _ = decode k T (∑ r ∈ Finset.range N, t ^ r • O r) :=
      originalPrismNativeTernaryWeighted_outputD31 ad hx hw p q₁ q₂ q₃ z N i j l m t a c e
    _ = (∑ r ∈ Finset.range N, t ^ r • decode k T (O r)) := by simp only [map_sum, map_smul]
    _ = (∑ r ∈ Finset.range N, t ^ r • (Q r - decode k T (DiagonalBar.Prism.previous f r) + t • decode k T (f r))) :=
      Finset.sum_congr rfl (fun r _ =>
        congrArg (fun y : ordinary k I => t ^ r • y) ((hO r).symm.trans (hRow r)))
    _ = _ := by simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hComm]

#print axioms originalPrismNativeTernaryBalanceRowValue31
#print axioms originalPrismNativeTernaryWeighted_lagBalance31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
