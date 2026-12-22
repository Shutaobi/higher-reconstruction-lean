import HigherReconstruction.HHBarCharPrismOriginalSingletonWeightedSignedBalance31
import HigherReconstruction.HHBarCharPrismOriginalSingletonNativeEndpointWeighted31
import HigherReconstruction.HHBarCharPrismOriginalSingletonNativeDPrevious31
import HigherReconstruction.HHBarCharPrismOriginalSingletonNativeInputCancel31
import HigherReconstruction.HHBarCharPrismOriginalSingletonPreviousCutoff31

/-! Exact signed native arity-one identity at the proved finite cutoff of the same original relative cocycle. Not a statement about arbitrary arities or whole Hochschild comparison. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism
open scoped BigOperators

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}


/-- At precisely the pointwise cutoff supplied by the original z, the
actual native weighted singleton has the signed current input on the
actual native differential, and the two original endpoint products. -/
theorem originalPrismSingletonNativeAtCutoff31 (ad : Adapted T b)
    {u₀ : End k I} (hu : u₀ ∈ Point.E (omitted0 k T) 3) (hd : wt 1 u₀)
    (p q : ℤ) (z : Relative (twistOdd ad hu hd) p)
    (i j : Bool) (t : k)
    (x : ((deform ad hu hd).reduced (time i t) (time j t)).X q) :
    let M := deform ad hu hd
    let C := M.reduced (time i t) (time j t)
    let σ := koszulSign k (p + 1);
    ∃ K : ℕ, ∀ N ≥ K,
      (C.d (p + q) (originalPrismSingletonNativeWeighted31 M ad p q z N i j t x)).val =
        -(σ • (originalPrismSingletonNativeWeighted31 M ad p (q + 1) z N i j t
          (C.d q x)).val) +
        σ • (∑ n ∈ Finset.range N, t ^ n • ((koszulSign k ((p + 1) * q) • x.val) *
          decode k T (DiagonalBar.Prism.ev (z.co n) i []))) -
        (∑ n ∈ Finset.range N, t ^ n • ((σ •
          decode k T (DiagonalBar.Prism.ev (z.co n) j [])) * x.val)) := by
  intro M C σ
  let W := twistOdd ad hu hd
  let a := MatrixBar.encode x
  obtain ⟨K, hK⟩ := originalPrismSingletonPrevious_alignCut31 ad p z i j a
  refine ⟨K, ?_⟩
  intro N hN
  let D₁ := ∑ n ∈ Finset.range N,
    t ^ n • (source ad).d (DiagonalBar.Prism.ev (z.co n) j [(a, i)])
  let P₁ := fun r => DiagonalBar.Prism.previous
    (fun n => DiagonalBar.Prism.shifted W p (z.co n) j [(a, i)]) r
  let F₁ := ∑ n ∈ Finset.range N, t ^ n • DiagonalBar.Prism.front (source ad) p (z.co n) [(a, i)]
  let B₁ := ∑ n ∈ Finset.range N, t ^ n • DiagonalBar.Prism.back (source ad) (z.co n) j [(a, i)]
  let I₁ := originalPrismSingletonWeighted31 ad p z N i j t ((source ad).d a)
  let I₂ := t • (σ • originalPrismSingletonWeighted31 ad p z N i j t (W.shear j i a))
  let I₃ := originalPrismSingletonWeighted31 ad p z N i j t (MatrixBar.encode (C.d q x))
  have hCut : (∑ r ∈ Finset.range (N + 1), t ^ r • P₁ r) =
      ∑ r ∈ Finset.range N, t ^ r • P₁ r := hK N hN t
  have hRaw : D₁ + (∑ r ∈ Finset.range N, t ^ r • P₁ r) =
      -(σ • I₁) + σ • F₁ - B₁ :=
    originalPrismSingletonWeightedSignedBalance31 ad p z N i j t a
  have hInput : -(σ • I₁) - I₂ = -(σ • I₃) :=
    originalPrismSingletonNativeInput_cancel31 ad hu hd p q z N i j t x
  have hJoin : D₁ + (∑ r ∈ Finset.range (N + 1), t ^ r • P₁ r) - I₂ =
      -(σ • I₃) + σ • F₁ - B₁ := by
    rw [hCut, hRaw]
    calc
      _ = (-(σ • I₁) - I₂) + σ • F₁ - B₁ := by abel
      _ = _ := congrArg (fun y : MatrixBar.L k T => y + σ • F₁ - B₁) hInput
  have hD :
      (C.d (p + q) (originalPrismSingletonNativeWeighted31 M ad p q z N i j t x)).val =
        decode k T (D₁ + (∑ r ∈ Finset.range (N + 1), t ^ r • P₁ r) - I₂) :=
    originalPrismSingletonNativeD_previous31 ad hu hd p q z N i j t x
  have hReadInput :
      (originalPrismSingletonNativeWeighted31 M ad p (q + 1) z N i j t (C.d q x)).val =
        decode k T I₃ :=
    originalPrismSingletonNativeWeighted_value31 M ad p (q + 1) z N i j t (C.d q x)
  have hFront : decode k T F₁ =
      ∑ n ∈ Finset.range N, t ^ n • ((koszulSign k ((p + 1) * q) • x.val) *
        decode k T (DiagonalBar.Prism.ev (z.co n) i [])) :=
    originalPrismSingletonNativeFrontWeighted_value31 M ad p q z N i j t x
  have hBack : decode k T B₁ =
      ∑ n ∈ Finset.range N, t ^ n • ((σ • decode k T (DiagonalBar.Prism.ev (z.co n) j [])) *
        x.val) :=
    originalPrismSingletonNativeBackWeighted_value31 M ad p q z N i j t x
  calc
    _ = decode k T (-(σ • I₃) + σ • F₁ - B₁) :=
      hD.trans (congrArg (decode k T) hJoin)
    _ = -(σ • decode k T I₃) + σ • decode k T F₁ - decode k T B₁ := by
      simp only [map_sub, map_add, map_neg, map_smul]
    _ = _ := by rw [← hReadInput, hFront, hBack]

#print axioms originalPrismSingletonNativeAtCutoff31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
