import HigherReconstruction.HHBarCharPrismOriginalNativeQuaternaryEndpoints31

/-! The exact original endpoint products, with the original theta
signs, vanish at the common pointwise suffix/prefix cutoff. -/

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

theorem originalPrismNativeQuaternaryEndpoints_finite31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ q₃ q₄ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (i j l m s : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time m t) (time s t)).X q₁)
    (c : ((deform ad hx hw).reduced (time l t) (time m t)).X q₂)
    (e : ((deform ad hx hw).reduced (time j t) (time l t)).X q₃)
    (h : ((deform ad hx hw).reduced (time i t) (time j t)).X q₄) :
    let M := deform ad hx hw
    let A := fun r => (originalPrismNativeQuaternaryFront31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h).val
    let B := fun r => (originalPrismNativeQuaternaryBack31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h).val
    ∃ K : ℕ, ∀ r ≥ K, A r = 0 ∧ B r = 0 := by
  intro M A B
  let w : DiagonalBar.Prism.Path k (Index k T) := [(MatrixBar.encode a, m), (MatrixBar.encode c, l), (MatrixBar.encode e, j), (MatrixBar.encode h, i)]
  let tail : DiagonalBar.Prism.Path k (Index k T) := [(MatrixBar.encode c, l), (MatrixBar.encode e, j), (MatrixBar.encode h, i)]
  let pre : DiagonalBar.Prism.Path k (Index k T) := [(MatrixBar.encode a, m), (MatrixBar.encode c, l), (MatrixBar.encode e, j)]
  obtain ⟨Kfront, hA⟩ := z.finite m tail
  obtain ⟨Kback, hB⟩ := z.finite s pre
  refine ⟨max Kfront Kback, ?_⟩
  intro r hr
  have hTail : DiagonalBar.Prism.ev (z.co r) m tail = 0 :=
    hA r ((Nat.le_max_left Kfront Kback).trans hr)
  have hPre : DiagonalBar.Prism.ev (z.co r) s pre = 0 :=
    hB r ((Nat.le_max_right Kfront Kback).trans hr)
  have hFront : DiagonalBar.Prism.front (source ad) p (z.co r) w = 0 := by
    change MatrixBar.product k T
      (DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) (p + 1) (MatrixBar.encode a))
      (DiagonalBar.Prism.ev (z.co r) m tail) = 0
    rw [hTail, map_zero]
  have hBack : DiagonalBar.Prism.back (source ad) (z.co r) s w = 0 := by
    change MatrixBar.product k T
      (DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) 1 (DiagonalBar.Prism.ev (z.co r) s pre))
      (MatrixBar.encode h) = 0
    simp only [hPre, map_zero, LinearMap.zero_apply]
  have hFrontVal : decode k T (DiagonalBar.Prism.front (source ad) p (z.co r) w) = A r :=
    originalPrismNativeQuaternaryFront_read31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
  have hBackVal : decode k T (DiagonalBar.Prism.back (source ad) (z.co r) s w) = B r :=
    originalPrismNativeQuaternaryBack_read31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h
  exact ⟨hFrontVal.symm.trans (by rw [hFront, map_zero]),
    hBackVal.symm.trans (by rw [hBack, map_zero])⟩

#print axioms originalPrismNativeQuaternaryEndpoints_finite31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
