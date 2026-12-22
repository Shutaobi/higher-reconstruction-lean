import HigherReconstruction.HHBarCharPrismOriginalWordParitySlotLinear31
import HigherReconstruction.HHBarCharPrismOriginalRawSlotEnumeration31
import HigherReconstruction.HHBarCharPrismOriginalRawInsideSlotSum31
import HigherReconstruction.HHBarCharPrismOriginalNativeTypedFaceSum31

/-! Linearize the same ordered negative replacement rows over the
original finite slot list. This coefficient identity is independent
of the native typed proof that each field replacement is legal. -/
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

theorem originalPrismFieldReplacementWeightedSum_read31
    (ad : Adapted T b) (W : DiagonalBar.Prism.Odd (source ad))
    (F : DiagonalBar.Prism.Family k (Index k T)) (i : Bool) (t : k)
    (w : DiagonalBar.Prism.Path k (Index k T)) :
    let Row : OriginalPrismWordSlot31 k (Index k T) → k × DiagonalBar.Prism.Path k (Index k T) :=
      fun u => ((-1 : k), originalPrismWordSignedPrefix31 (MatrixBar.g (k := k) (T := T)) u.pre ++
        ((((source ad).d u.arrow + t • W.shear (DiagonalBar.Prism.stop i u.pre) u.sourceTag u.arrow),
          u.sourceTag) :: u.post))
    originalPrismRawWeightedFaceSum31 F i ((originalPrismWordSlots31 w).map Row) +
        originalPrismWordConstantMerges31 (source ad) (DiagonalBar.Prism.ev F i) w =
      DiagonalBar.Prism.inside W false i (DiagonalBar.Prism.ev F i) w +
        t • DiagonalBar.Prism.inside W true i (DiagonalBar.Prism.ev F i) w := by
  intro Row
  let Eval (u : k × DiagonalBar.Prism.Path k (Index k T)) : MatrixBar.L k T :=
    u.1 • DiagonalBar.Prism.ev F i u.2
  let F₀ := originalPrismWordReplacementValue31 W false i (DiagonalBar.Prism.ev F i)
  let F₁ := originalPrismWordReplacementValue31 W true i (DiagonalBar.Prism.ev F i)
  have hValue (u : OriginalPrismWordSlot31 k (Index k T)) :
      Eval (Row u) = F₀ u + t • F₁ u := by
    let E := originalPrismWordSlotLinear31 F i u.sourceTag
      (originalPrismWordSignedPrefix31 (MatrixBar.g (k := k) (T := T)) u.pre) u.post
    let a := (source ad).d u.arrow
    let c := W.shear (DiagonalBar.Prism.stop i u.pre) u.sourceTag u.arrow
    change (-1 : k) • E (a + t • c) = -E a + t • (-E c)
    rw [map_add, map_smul, neg_one_smul, smul_neg]
    abel
  have hFin (vs : List (OriginalPrismWordSlot31 k (Index k T))) :
      (vs.map (Eval ∘ Row)).sum = (vs.map F₀).sum + t • (vs.map F₁).sum := by
    induction vs with
    | nil => simp
    | cons u vs ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, hValue u, ih, smul_add]
      abel
  have hRaw : originalPrismRawWeightedFaceSum31 F i ((originalPrismWordSlots31 w).map Row) =
      ((originalPrismWordSlots31 w).map (Eval ∘ Row)).sum := by
    change (((originalPrismWordSlots31 w).map Row).map Eval).sum = _
    rw [List.map_map]
  have h₀ : DiagonalBar.Prism.inside W false i (DiagonalBar.Prism.ev F i) w =
      ((originalPrismWordSlots31 w).map F₀).sum +
        originalPrismWordConstantMerges31 (source ad) (DiagonalBar.Prism.ev F i) w :=
    originalPrismWord_inside_slotSum31 W false i (DiagonalBar.Prism.ev F i) w
  have h₁ : DiagonalBar.Prism.inside W true i (DiagonalBar.Prism.ev F i) w =
      ((originalPrismWordSlots31 w).map F₁).sum :=
    originalPrismWord_inside_true_slotSum31 W i (DiagonalBar.Prism.ev F i) w
  rw [hRaw, hFin (originalPrismWordSlots31 w), h₀, h₁]
  abel

#print axioms originalPrismFieldReplacementWeightedSum_read31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
