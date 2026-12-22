import HigherReconstruction.HHBarCharPrismOriginalNativeBinaryOutputAtLagCut31
import HigherReconstruction.HHBarCharPrismOriginalNativeBinaryInputAndEnds31
import HigherReconstruction.HHBarCharPrismOriginalNativeBinaryFiveTermsWeight31

/-! The actual original binary identity at its pointwise lag cutoff.
Both shifted binary reads and the collapsed singleton are on the
original i→l native Hom at their exact degrees. The endpoints use the
two original unshifted singletons. Only their ordinary values are added,
with the same t^r in all five terms. No larger arity or uniform cutoff. -/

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

theorem originalPrismNativeBinaryAtCutoff31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (i j l : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time j t) (time l t)).X q₁)
    (c : ((deform ad hx hw).reduced (time i t) (time j t)).X q₂) :
    let M := deform ad hx hw
    let C := M.reduced (time i t) (time l t)
    let m := p + q₁ + q₂ - 1
    let σ := koszulSign k (p + 1)
    let τ := koszulSign k (q₁ - 1)
    let da := (M.reduced (time j t) (time l t)).d q₁ a
    let dc := (M.reduced (time i t) (time j t)).d q₂ c
    let mid := originalPrismNativeSignedMiddleProduct31 M q₁ q₂ i j l t a c
    let L₁ : ℕ → C.X (p + (q₁ + 1) + q₂ - 1) := fun r =>
      originalPrismNativeBinaryCoeff31 M ad p (q₁ + 1) q₂ z r i j l t da c
    let V₁ : ℕ → C.X (p + (q₁ + q₂)) := fun r =>
      originalPrismSingletonNativeCoeff31 M ad p (q₁ + q₂) z r i l t mid
    let L₂ : ℕ → C.X (p + q₁ + (q₂ + 1) - 1) := fun r =>
      originalPrismNativeBinaryCoeff31 M ad p q₁ (q₂ + 1) z r i j l t a dc
    let F (r : ℕ) : ordinary k I := (koszulSign k ((p + 1) * q₁) • a.val) *
      (originalPrismSingletonNativeCoeff31 M ad p q₂ z r i j t c).val
    let B (r : ℕ) : ordinary k I := (koszulSign k (p + q₁) •
      (originalPrismSingletonNativeCoeff31 M ad p q₁ z r j l t a).val) * c.val
    ∃ K : ℕ, ∀ N ≥ K + 1,
      (C.d m (originalPrismNativeBinaryWeighted31 M ad p q₁ q₂ z N i j l t a c)).val =
        -(σ • (∑ r ∈ Finset.range N, t ^ r • (L₁ r).val)) +
          σ • (∑ r ∈ Finset.range N, t ^ r • (V₁ r).val) -
          σ • (τ • (∑ r ∈ Finset.range N, t ^ r • (L₂ r).val)) +
          σ • (∑ r ∈ Finset.range N, t ^ r • F r) -
          ∑ r ∈ Finset.range N, t ^ r • B r := by
  intro M C m σ τ da dc mid L₁ V₁ L₂ F B
  obtain ⟨K, hK⟩ := originalPrismNativeBinaryWeighted_outputD_atLagCut31 ad hx hw p q₁ q₂ z i j l t a c
  refine ⟨K, ?_⟩
  intro N hN
  let D₀ := source ad
  let W := twistOdd ad hx hw
  let w : DiagonalBar.Prism.Path k (Index k T) := [(MatrixBar.encode a, j), (MatrixBar.encode c, i)]
  let R (r : ℕ) : MatrixBar.L k T :=
    σ • (DiagonalBar.Prism.inside W false l (DiagonalBar.Prism.ev (z.co r) l) w +
      t • DiagonalBar.Prism.inside W true l (DiagonalBar.Prism.ev (z.co r) l) w) +
      σ • DiagonalBar.Prism.front D₀ p (z.co r) w - DiagonalBar.Prism.back D₀ (z.co r) l w
  have hOut :
      (C.d m (originalPrismNativeBinaryWeighted31 M ad p q₁ q₂ z N i j l t a c)).val =
        decode k T (∑ r ∈ Finset.range N, t ^ r • R r) := hK N hN
  have hRow (r : ℕ) : decode k T (R r) =
      -(σ • (L₁ r).val) + σ • (V₁ r).val - σ • (τ • (L₂ r).val) + σ • F r - B r :=
    originalPrismNativeBinaryInputAndEnds_value31 ad hx hw p q₁ q₂ z r i j l t a c
  calc
    _ = decode k T (∑ r ∈ Finset.range N, t ^ r • R r) := hOut
    _ = ∑ r ∈ Finset.range N, t ^ r •
        (-(σ • (L₁ r).val) + σ • (V₁ r).val - σ • (τ • (L₂ r).val) + σ • F r - B r) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro r _
      exact ((decode k T).map_smul (t ^ r) (R r)).trans
        (congrArg (fun y : ordinary k I => t ^ r • y) (hRow r))
    _ = _ := originalPrismBinaryFiveTerms_weighted31 t σ τ N
      (fun r => (L₁ r).val) (fun r => (V₁ r).val) (fun r => (L₂ r).val) F B

#print axioms originalPrismNativeBinaryAtCutoff31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
