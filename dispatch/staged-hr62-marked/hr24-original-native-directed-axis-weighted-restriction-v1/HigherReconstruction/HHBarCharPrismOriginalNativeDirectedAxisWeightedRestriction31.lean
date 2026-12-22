import HigherReconstruction.HHBarCharPolyRestriction
import HigherReconstruction.HHBarCharFiberCycle
import HigherReconstruction.HHBarCharBiCocycle
import HigherReconstruction.HHBarCharSpliceMonoFace
import HigherReconstruction.HHBarCharFrame
import HigherReconstruction.HHBarCharPrismOriginalNativeTypedPath31
import HigherReconstruction.HHBarCharPrismOriginalNativeHomogeneousWordCoeff31

/-! Read the original directed-axis restriction on the same native
typed monochrome word. The finite cutoff is chosen only after its
tensor is fixed; no identification of relative HH groups is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Prism

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped BigOperators

variable {k A : Type*} [Field k] {g : A → ℤ} {D : RawDG k g} {W : Odd D} {p : ℤ}

theorem originalPrismMonoWeightedAxisSymbol31 (z : Relative W p)
    (i : Bool) (t : k) (w : Path k A) (hw : Mono i w) :
    ∃ K : ℕ, ∀ N ≥ K,
      (∑ r ∈ Finset.range N, t^r • ev (z.co r) i w) =
        DiagonalBar.symbol ((restrictZ z i).specialize t) (tensor w) := by
  let v : V k A := tensor w
  obtain ⟨K, hK⟩ := eventually_value z i t v
  refine ⟨K, fun N hN => ?_⟩
  let E : D.bar.cycles p →ₗ[k] L k A := {
    toFun a := corestrict (a.val v)
    map_add' a b := map_add corestrict (a.val v) (b.val v)
    map_smul' c a := map_smul corestrict c (a.val v) }
  have hAxis : E (partialValue z i t N) =
      DiagonalBar.symbol ((restrictZ z i).specialize t) v := by
    rw [restrictZ_specialize]
    exact congrArg (fun a : V k A => corestrict a) (hK N hN)
  calc
    _ = ∑ r ∈ Finset.range N, t^r • E (z.restriction i r) := by
      exact Finset.sum_congr rfl (fun r _ =>
        congrArg (fun a : L k A => t^r • a) (z.agrees i r w hw))
    _ = E (partialValue z i t N) := by
      rw [partialValue, map_sum]
      exact Finset.sum_congr rfl (fun r _ => (map_smul E _ _).symm)
    _ = _ := hAxis

#print axioms originalPrismMonoWeightedAxisSymbol31

end HigherReconstruction.Characteristic.DiagonalBar.Prism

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

theorem originalPrismNativeTypedAxisWeightedCoeff_read31
    (M : Omission T b) (ad : Adapted T b) (p q : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (i j : Bool) (t : k) (w : DiagonalBar.Prism.Path k (Index k T))
    (h : OriginalPrismNativeTypedPath31 M t i j q w)
    (hw : DiagonalBar.Prism.Mono i w) :
    let H := originalPrismNativeTypedPath_grade_stop31 M t h
    let U (r : ℕ) := originalPrismNativeHomogeneousWordCoeff31 M ad p q z r i t w H.2
    j = i ∧ ∃ K : ℕ, ∀ N ≥ K,
      MatrixBar.encode (∑ r ∈ Finset.range N, t^r • U r) =
        DiagonalBar.symbol ((restrictZ z i).specialize t) (DiagonalBar.Prism.tensor w) := by
  intro H U
  refine ⟨H.1.symm.trans (DiagonalBar.Splice.stop_mono hw), ?_⟩
  obtain ⟨K, hK⟩ := originalPrismMonoWeightedAxisSymbol31 z i t w hw
  refine ⟨K, fun N hN => ?_⟩
  have hCoeff (r : ℕ) :
      MatrixBar.coordinates k T (q + p + 1) (U r) = DiagonalBar.Prism.ev (z.co r) i w :=
    originalPrismNativeHomogeneousWordCoeff_encode31 M ad p q z r i t w H.2
  have hRead : MatrixBar.encode (∑ r ∈ Finset.range N, t^r • U r) =
      ∑ r ∈ Finset.range N, t^r • DiagonalBar.Prism.ev (z.co r) i w := by
    change MatrixBar.coordinates k T (q + p + 1) (∑ r ∈ Finset.range N, t^r • U r) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_smul, hCoeff r]
  exact hRead.trans (hK N hN)

#print axioms originalPrismNativeTypedAxisWeightedCoeff_read31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
