import HigherReconstruction.HHBarCharPrismOriginalNativeTypedPath31
import HigherReconstruction.HHBarCharPrismOriginalNativeWordCons31
import HigherReconstruction.HHBarCharPrismOriginalWordParitySlotLinear31
import HigherReconstruction.HHBarCharPrismOriginalRawSlotEnumeration31
import HigherReconstruction.HHBarCharPrismOriginalSingletonNativeInputEncodeD31

/-! Each actual field differential replacement occurs once in the same
target-first slot list. The literal surviving prefix carries the old
parityX; the selected arrow uses its own actual native fibre. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Prism

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ} {D : RawDG k g}

def originalPrismWordFieldReplacement31 (W : Odd D) (i : Bool) (t : k)
    (u : OriginalPrismWordSlot31 k A) : Path k A :=
  originalPrismWordSignedPrefix31 g u.pre ++
    ((D.d u.arrow + t • W.shear (stop i u.pre) u.sourceTag u.arrow, u.sourceTag) :: u.post)

def originalPrismWordFieldReplacementRows31 (W : Odd D) (i : Bool) (t : k) (w : Path k A) :
    List (k × Path k A) :=
  (originalPrismWordSlots31 w).map (fun u => ((-1 : k), originalPrismWordFieldReplacement31 W i t u))

theorem originalPrismWordFieldReplacementRows_length31 (W : Odd D) (i : Bool) (t : k) (w : Path k A) :
    (originalPrismWordFieldReplacementRows31 W i t w).length = w.length := by
  rw [originalPrismWordFieldReplacementRows31, List.length_map, originalPrismWordSlots_length31]

end HigherReconstruction.Characteristic.DiagonalBar.Prism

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

theorem originalPrismNativeTypedPath_fieldReplacementCensus31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (t : k) {m i : Bool} {q : ℤ} {w : DiagonalBar.Prism.Path k (Index k T)}
    (h : OriginalPrismNativeTypedPath31 (deform ad hx hw) t m i q w) :
    ∀ u ∈ originalPrismWordSlots31 w,
      OriginalPrismNativeTypedPath31 (deform ad hx hw) t m i (q + 1)
        (originalPrismWordFieldReplacement31 (twistOdd ad hx hw) m t u) := by
  let M := deform ad hx hw
  let W := twistOdd ad hx hw
  induction h with
  | nil i =>
    intro u hu
    simp [originalPrismWordSlots31] at hu
  | cons i j m q w d a hTail ih =>
    intro u hu
    rw [originalPrismWordSlots31, List.mem_cons] at hu
    rcases hu with hHead | hLater
    · subst u
      let C := M.reduced (time j t) (time m t)
      let da : C.X (d + 1) := C.d d a
      have hD : MatrixBar.encode da =
          (source ad).d (MatrixBar.encode a) + t • W.shear m j (MatrixBar.encode a) :=
        originalPrismSingletonNativeInput_encodeD31 ad hx hw d j m t a
      have hPath := OriginalPrismNativeTypedPath31.cons i j m q w (d + 1) da hTail
      rw [hD] at hPath
      have hGrade : ((d + 1) - 1) + q = ((d - 1) + q) + 1 := by omega
      rw [hGrade] at hPath
      exact hPath
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hLater
      let a' : (M.reduced (time j t) (time m t)).X d := koszulSign k (d - 1) • a
      have hA : MatrixBar.encode a' = parityX (MatrixBar.g (k := k) (T := T)) (MatrixBar.encode a) :=
        originalPrismNativeWordParityHead_encode31 M d j m t a
      have hPath := OriginalPrismNativeTypedPath31.cons i j m (q + 1)
        (originalPrismWordFieldReplacement31 W j t v) d a' (ih v hv)
      rw [hA] at hPath
      have hGrade : (d - 1) + (q + 1) = ((d - 1) + q) + 1 := by omega
      rw [hGrade] at hPath
      exact hPath

theorem originalPrismNativeTypedPath_fieldReplacementRows31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (t : k) {m i : Bool} {q : ℤ} {w : DiagonalBar.Prism.Path k (Index k T)}
    (h : OriginalPrismNativeTypedPath31 (deform ad hx hw) t m i q w) :
    ∀ u ∈ originalPrismWordFieldReplacementRows31 (twistOdd ad hx hw) m t w,
      OriginalPrismNativeTypedPath31 (deform ad hx hw) t m i (q + 1) u.2 := by
  intro u hu
  change u ∈ (originalPrismWordSlots31 w).map
    (fun v => ((-1 : k), originalPrismWordFieldReplacement31 (twistOdd ad hx hw) m t v)) at hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  exact originalPrismNativeTypedPath_fieldReplacementCensus31 ad hx hw t h v hv

#print axioms originalPrismWordFieldReplacement31
#print axioms originalPrismWordFieldReplacementRows31
#print axioms originalPrismWordFieldReplacementRows_length31
#print axioms originalPrismNativeTypedPath_fieldReplacementCensus31
#print axioms originalPrismNativeTypedPath_fieldReplacementRows31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
