import HigherReconstruction.HHBarCharMatrixPath
import HigherReconstruction.HHBarCharPairCycle

/-! Exact fixed-word support for the two original ternary endpoint
faces. The front uses the (c,e) suffix at l, and the back uses the
(a,c) prefix at m. This is independent of the four-path lag cutoff. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

theorem originalPrismNativeTernaryEndpoints_support31
    (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (i j l m : Bool) (t : k)
    (a : (M.reduced (time l t) (time m t)).X q₁)
    (c : (M.reduced (time j t) (time l t)).X q₂)
    (e : (M.reduced (time i t) (time j t)).X q₃) :
    let w : DiagonalBar.Prism.Path k (Index k T) := [(MatrixBar.encode a, l), (MatrixBar.encode c, j), (MatrixBar.encode e, i)]
    ∃ K : ℕ, ∀ r ≥ K,
      DiagonalBar.Prism.front (source ad) p (z.co r) w = 0 ∧
      DiagonalBar.Prism.back (source ad) (z.co r) m w = 0 := by
  intro w
  let a₀ := MatrixBar.encode a
  let c₀ := MatrixBar.encode c
  let e₀ := MatrixBar.encode e
  let tail : DiagonalBar.Prism.Path k (Index k T) := [(c₀, j), (e₀, i)]
  let pre : DiagonalBar.Prism.Path k (Index k T) := [(a₀, l), (c₀, j)]
  obtain ⟨F, hF⟩ := z.finite l tail
  obtain ⟨B, hB⟩ := z.finite m pre
  refine ⟨max F B, ?_⟩
  intro r hr
  have hTail : DiagonalBar.Prism.ev (z.co r) l tail = 0 :=
    hF r ((Nat.le_max_left F B).trans hr)
  have hPre : DiagonalBar.Prism.ev (z.co r) m pre = 0 :=
    hB r ((Nat.le_max_right F B).trans hr)
  constructor
  · change MatrixBar.product k T
      (DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) (p + 1) a₀)
      (DiagonalBar.Prism.ev (z.co r) l tail) = 0
    rw [hTail, map_zero]
  · change MatrixBar.product k T
      (DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) 1 (DiagonalBar.Prism.ev (z.co r) m pre)) e₀ = 0
    simp only [hPre, map_zero, LinearMap.zero_apply]

#print axioms originalPrismNativeTernaryEndpoints_support31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
