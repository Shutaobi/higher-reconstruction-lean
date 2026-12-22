import HigherReconstruction.HHBarCharPrismOriginalNativeBinaryPreviousWeight31
import HigherReconstruction.HHBarCharPrismOriginalNativeBinaryOutputD31

/-! The verified output d_t is the weighted original binary cocycle
read with its input-shear term at the same lag cutoff. No t specialization
or quotient, and no move of either endpoint or constant middle face. -/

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

theorem originalPrismNativeBinaryWeighted_outputD_atLagCut31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (i j l : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time j t) (time l t)).X q₁)
    (c : ((deform ad hx hw).reduced (time i t) (time j t)).X q₂) :
    let M := deform ad hx hw
    let W := twistOdd ad hx hw
    let D₀ := source ad
    let C := M.reduced (time i t) (time l t)
    let m := p + q₁ + q₂ - 1
    let σ := koszulSign k (p + 1)
    let w : DiagonalBar.Prism.Path k (Index k T) := [(MatrixBar.encode a, j), (MatrixBar.encode c, i)]
    ∃ K : ℕ, ∀ N ≥ K + 1,
      (C.d m (originalPrismNativeBinaryWeighted31 M ad p q₁ q₂ z N i j l t a c)).val =
        decode k T (∑ r ∈ Finset.range N, t ^ r •
          (σ • (DiagonalBar.Prism.inside W false l (DiagonalBar.Prism.ev (z.co r) l) w +
            t • DiagonalBar.Prism.inside W true l (DiagonalBar.Prism.ev (z.co r) l) w) +
            σ • DiagonalBar.Prism.front D₀ p (z.co r) w -
            DiagonalBar.Prism.back D₀ (z.co r) l w)) := by
  intro M W D₀ C m σ w
  obtain ⟨K, hK⟩ := originalPrismNativeBinaryPrevious_weighted31 ad hx hw p q₁ q₂ z i j l t a c
  refine ⟨K, ?_⟩
  intro N hN
  let V (r : ℕ) := DiagonalBar.Prism.ev (z.co r) l w
  let S (r : ℕ) := W.shear l i (V r)
  let I₀ (r : ℕ) := DiagonalBar.Prism.inside W false l (DiagonalBar.Prism.ev (z.co r) l) w
  let I₁ (r : ℕ) := DiagonalBar.Prism.inside W true l (DiagonalBar.Prism.ev (z.co r) l) w
  let F₁ (r : ℕ) := DiagonalBar.Prism.front D₀ p (z.co r) w
  let B₁ (r : ℕ) := DiagonalBar.Prism.back D₀ (z.co r) l w
  let f (r : ℕ) := DiagonalBar.Prism.shifted W p (z.co r) l w
  let P₁ (r : ℕ) := DiagonalBar.Prism.previous f r
  let O (r : ℕ) := D₀.d (V r) + t • S r
  let R (r : ℕ) := σ • (I₀ r + t • I₁ r) + σ • F₁ r - B₁ r
  have hLag : (∑ r ∈ Finset.range N, t ^ r • P₁ r) =
      t • (∑ r ∈ Finset.range N, t ^ r • f r) := hK N hN
  have hCocycle (r : ℕ) : D₀.d (V r) =
      σ • I₀ r + σ • F₁ r - B₁ r - P₁ r := z.cocycle l w r
  have hShift (r : ℕ) : f r = S r - σ • I₁ r := rfl
  have hRow (r : ℕ) : O r = R r - P₁ r + t • f r := by
    change D₀.d (V r) + t • S r =
      (σ • (I₀ r + t • I₁ r) + σ • F₁ r - B₁ r) - P₁ r + t • f r
    rw [hCocycle, hShift]
    simp only [smul_add, smul_sub]
    rw [smul_comm t σ (I₁ r)]
    abel
  have hComm : (∑ r ∈ Finset.range N, t ^ r • (t • f r)) =
      t • (∑ r ∈ Finset.range N, t ^ r • f r) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun r _ => smul_comm (t ^ r) t (f r))
  have hSum : (∑ r ∈ Finset.range N, t ^ r • O r) =
      (∑ r ∈ Finset.range N, t ^ r • R r) -
        (∑ r ∈ Finset.range N, t ^ r • P₁ r) +
        t • (∑ r ∈ Finset.range N, t ^ r • f r) := by
    calc
      _ = ∑ r ∈ Finset.range N, t ^ r • (R r - P₁ r + t • f r) :=
        Finset.sum_congr rfl (fun r _ => congrArg (fun y : MatrixBar.L k T => t ^ r • y) (hRow r))
      _ = _ := by simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hComm]
  have hCancel : (∑ r ∈ Finset.range N, t ^ r • O r) = ∑ r ∈ Finset.range N, t ^ r • R r := by
    rw [hSum, hLag, sub_add_cancel]
  have hOutput :
      (C.d m (originalPrismNativeBinaryWeighted31 M ad p q₁ q₂ z N i j l t a c)).val =
        decode k T (∑ r ∈ Finset.range N, t ^ r • O r) :=
    originalPrismNativeBinaryWeighted_outputD31 ad hx hw p q₁ q₂ z N i j l t a c
  exact hOutput.trans (congrArg (decode k T) hCancel)

#print axioms originalPrismNativeBinaryWeighted_outputD_atLagCut31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
