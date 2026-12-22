import HigherReconstruction.HHBarCharPrismOriginalNativeBinaryShearTermsFinite31
import HigherReconstruction.HHBarCharPrismOriginalBinaryFace31

/-! Exact one-coefficient lag on the original ordered binary input.
The fixed word and its two literal shear replacements suffice. The
same K works for shifted, and K+1 for previous. -/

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

theorem originalPrismNativeBinaryShiftedPrevious_support31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (i j l : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time j t) (time l t)).X q₁)
    (c : ((deform ad hx hw).reduced (time i t) (time j t)).X q₂) :
    let W := twistOdd ad hx hw
    let w : DiagonalBar.Prism.Path k (Index k T) := [(MatrixBar.encode a, j), (MatrixBar.encode c, i)]
    let f := fun r => DiagonalBar.Prism.shifted W p (z.co r) l w
    ∃ K : ℕ, (∀ r ≥ K, f r = 0) ∧
      (∀ N ≥ K + 1, DiagonalBar.Prism.previous f N = 0) := by
  intro W w f
  let a₀ := MatrixBar.encode a
  let c₀ := MatrixBar.encode c
  let g₀ := MatrixBar.g (k := k) (T := T)
  obtain ⟨K, hK⟩ := originalPrismNativeBinaryShearTerms_finite31 ad hx hw p q₁ q₂ z i j l t a c
  have hShift (r : ℕ) (hr : K ≤ r) : f r = 0 := by
    obtain ⟨hBase, hFirst, hSecond⟩ := hK r hr
    have hInside :
        DiagonalBar.Prism.inside W true l (DiagonalBar.Prism.ev (z.co r) l) w =
          -DiagonalBar.Prism.ev (z.co r) l [(W.shear l j a₀, j), (c₀, i)] -
            DiagonalBar.Prism.ev (z.co r) l [(parityX g₀ a₀, j), (W.shear j i c₀, i)] :=
      originalPrism_inside_pair_deformation31 W (z.co r) i j l a₀ c₀
    change W.shear l i (DiagonalBar.Prism.ev (z.co r) l [(a₀, j), (c₀, i)]) -
      koszulSign k (p + 1) • DiagonalBar.Prism.inside W true l (DiagonalBar.Prism.ev (z.co r) l) w = 0
    rw [hBase, hInside, hFirst, hSecond]
    simp [DiagonalBar.Prism.Odd.shear]
  refine ⟨K, hShift, ?_⟩
  intro N hN
  cases N with
  | zero => rfl
  | succ r =>
    change f r = 0
    exact hShift r (Nat.le_of_succ_le_succ hN)

theorem originalPrismNativeBinaryPrevious_weighted31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (i j l : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time j t) (time l t)).X q₁)
    (c : ((deform ad hx hw).reduced (time i t) (time j t)).X q₂) :
    let W := twistOdd ad hx hw
    let w : DiagonalBar.Prism.Path k (Index k T) := [(MatrixBar.encode a, j), (MatrixBar.encode c, i)]
    let f := fun r => DiagonalBar.Prism.shifted W p (z.co r) l w
    ∃ K : ℕ, ∀ N ≥ K + 1,
      (∑ r ∈ Finset.range N, t ^ r • DiagonalBar.Prism.previous f r) =
        t • (∑ r ∈ Finset.range N, t ^ r • f r) := by
  intro W w f
  obtain ⟨K, hK⟩ := originalPrismNativeBinaryShiftedPrevious_support31 ad hx hw p q₁ q₂ z i j l t a c
  refine ⟨K, ?_⟩
  intro N hN
  have hEnd : DiagonalBar.Prism.previous f N = 0 := hK.2 N hN
  calc
    _ = ∑ r ∈ Finset.range (N + 1), t ^ r • DiagonalBar.Prism.previous f r := by
      rw [Finset.sum_range_succ, hEnd, smul_zero, add_zero]
    _ = ∑ r ∈ Finset.range N, t ^ (r + 1) • f r := by
      rw [Finset.sum_range_succ']
      simp [DiagonalBar.Prism.previous]
    _ = _ := by simp only [pow_succ', mul_smul, Finset.smul_sum]

#print axioms originalPrismNativeBinaryShiftedPrevious_support31
#print axioms originalPrismNativeBinaryPrevious_weighted31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
