import HigherReconstruction.HHBarCharMatrixPath
import HigherReconstruction.HHBarCharInject
import HigherReconstruction.HHBarCharPrismOriginalWordAppend31

/-! Decode one fixed raw arrow of a known suspended grade in its actual
original field fibre. The exact old MatrixBar inverse is used in both
directions; re-insertion leaves the original tagged path itself intact. -/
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


def originalPrismNativeFixedCutArrow31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (d : ℤ) (i j : Bool) (t : k) (pre : DiagonalBar.Prism.Path k (Index k T))
    (v : MatrixBar.L k T) (hv : DiagonalBar.Grade (MatrixBar.g (k := k) (T := T)) (d - 1) v) :
    ((deform ad hx hw).reduced (time j t) (time (DiagonalBar.Prism.stop i pre) t)).X d := by
  refine ⟨decode k T v, ?_⟩
  change decode k T v ∈ good k T d
  apply MatrixBar.decode_degree
  intro y hy
  have h := hv y hy
  change y.1 - 1 = d - 1 at h
  omega

theorem originalPrismNativeFixedCutArrow_encode31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (d : ℤ) (i j : Bool) (t : k) (pre : DiagonalBar.Prism.Path k (Index k T))
    (v : MatrixBar.L k T) (hv : DiagonalBar.Grade (MatrixBar.g (k := k) (T := T)) (d - 1) v) :
    MatrixBar.encode (originalPrismNativeFixedCutArrow31 ad hx hw d i j t pre v hv) = v := by
  have h : decode k T v ∈ good k T d :=
    (originalPrismNativeFixedCutArrow31 ad hx hw d i j t pre v hv).property
  exact MatrixBar.reencode h

theorem originalPrismNativeFixedCutArrow_fromEncode31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (d : ℤ) (i j : Bool) (t : k) (pre : DiagonalBar.Prism.Path k (Index k T))
    (a : ((deform ad hx hw).reduced (time j t) (time (DiagonalBar.Prism.stop i pre) t)).X d) :
    originalPrismNativeFixedCutArrow31 ad hx hw d i j t pre (MatrixBar.encode a)
      ((MatrixBar.frame ad).grade a) = a :=
  Subtype.ext (MatrixBar.read_encode a)

theorem originalPrismNativeFixedCutArrow_encode_iff31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (d : ℤ) (i j : Bool) (t : k) (pre : DiagonalBar.Prism.Path k (Index k T))
    (v : MatrixBar.L k T) :
    (∃ a : ((deform ad hx hw).reduced (time j t) (time (DiagonalBar.Prism.stop i pre) t)).X d,
      MatrixBar.encode a = v) ↔ DiagonalBar.Grade (MatrixBar.g (k := k) (T := T)) (d - 1) v := by
  constructor
  · rintro ⟨a, rfl⟩
    exact (MatrixBar.frame ad).grade a
  · intro hv
    exact ⟨originalPrismNativeFixedCutArrow31 ad hx hw d i j t pre v hv,
      originalPrismNativeFixedCutArrow_encode31 ad hx hw d i j t pre v hv⟩

theorem originalPrismNativeFixedCutArrow_word_stop31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (d : ℤ) (i j : Bool) (t : k) (pre post : DiagonalBar.Prism.Path k (Index k T))
    (v : MatrixBar.L k T) (hv : DiagonalBar.Grade (MatrixBar.g (k := k) (T := T)) (d - 1) v) :
    let a := originalPrismNativeFixedCutArrow31 ad hx hw d i j t pre v hv
    let w := pre ++ ((v, j) :: post)
    let w' := pre ++ ((MatrixBar.encode a, j) :: post)
    w' = w ∧ DiagonalBar.Prism.stop i w' = DiagonalBar.Prism.stop j post := by
  intro a w w'
  have hEnc : MatrixBar.encode a = v :=
    originalPrismNativeFixedCutArrow_encode31 ad hx hw d i j t pre v hv
  have hWord : w' = w := congrArg (fun u => pre ++ ((u, j) :: post)) hEnc
  have hStop : DiagonalBar.Prism.stop i w = DiagonalBar.Prism.stop j post :=
    (originalPrismWord_stop_append31 i pre ((v, j) :: post)).trans rfl
  exact ⟨hWord, (congrArg (DiagonalBar.Prism.stop i) hWord).trans hStop⟩

#print axioms originalPrismNativeFixedCutArrow31
#print axioms originalPrismNativeFixedCutArrow_encode31
#print axioms originalPrismNativeFixedCutArrow_fromEncode31
#print axioms originalPrismNativeFixedCutArrow_encode_iff31
#print axioms originalPrismNativeFixedCutArrow_word_stop31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
