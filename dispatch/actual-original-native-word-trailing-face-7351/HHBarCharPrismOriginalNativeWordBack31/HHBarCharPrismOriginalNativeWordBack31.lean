import HigherReconstruction.HHBarCharPrismOriginalWordAppend31
import HigherReconstruction.HHBarCharPrismOriginalNativeHomogeneousWordCoeff31
import HigherReconstruction.HHBarCharPrismOriginalNativeWordCons31

/-! Native external right face on the same original tagged snoc.
The literal prefix coefficient stays in the actual fibre
stop(m,prefix) → m, and the genuine last arrow starts at i. -/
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


def originalPrismNativeWordBack31
    (M : Omission T b) (ad : Adapted T b) (p q d : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i m : Bool) (t : k) (w : DiagonalBar.Prism.Path k (Index k T))
    (hW : DiagonalBar.Prism.tensor w ∈ Homogeneous k (MatrixBar.g (k := k) (T := T)) q)
    (a : (M.reduced (time i t) (time (DiagonalBar.Prism.stop m w) t)).X d) :
    (M.reduced (time i t) (time m t)).X (q + (d - 1) + p + 1 + 1) := by
  let B := originalPrismNativeHomogeneousWordCoeff31 M ad p q z r m t w hW
  let s := koszulSign k (q + p + 1)
  have hB : s • B.val ∈ good k T (q + p + 1) :=
    (space k T (q + p + 1)).smul_mem s B.property
  refine ⟨(s • B.val) * a.val, ?_⟩
  change (s • B.val) * a.val ∈ good k T (q + (d - 1) + p + 1 + 1)
  rw [show q + (d - 1) + p + 1 + 1 = (q + p + 1) + d by omega]
  exact good_mul hB a.property

theorem originalPrismNativeWordBack_read31
    (M : Omission T b) (ad : Adapted T b) (p q d : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i m : Bool) (t : k) (w : DiagonalBar.Prism.Path k (Index k T))
    (hW : DiagonalBar.Prism.tensor w ∈ Homogeneous k (MatrixBar.g (k := k) (T := T)) q)
    (a : (M.reduced (time i t) (time (DiagonalBar.Prism.stop m w) t)).X d) :
    let w' := w ++ [(MatrixBar.encode a, i)]
    DiagonalBar.Prism.stop m w' = i ∧
      DiagonalBar.Prism.tensor w' ∈ Homogeneous k (MatrixBar.g (k := k) (T := T)) (q + (d - 1)) ∧
      decode k T (DiagonalBar.Prism.back (source ad) (z.co r) m w') =
        (originalPrismNativeWordBack31 M ad p q d z r i m t w hW a).val := by
  intro w'
  have hNil : DiagonalBar.Prism.tensor ([] : DiagonalBar.Prism.Path k (Index k T)) ∈
      Homogeneous k (MatrixBar.g (k := k) (T := T)) 0 :=
    word_grade (MatrixBar.g (k := k) (T := T)) []
  have hLast := originalPrismNativeWordCons_grade_stop31 M d 0 i i
    (DiagonalBar.Prism.stop m w) t a [] rfl hNil
  have hLastGr : DiagonalBar.Prism.tensor [(MatrixBar.encode a, i)] ∈
      Homogeneous k (MatrixBar.g (k := k) (T := T)) (d - 1) := by
    simpa only [add_zero] using hLast.2
  refine ⟨?_, ?_, ?_⟩
  · change DiagonalBar.Prism.stop m (w ++ [(MatrixBar.encode a, i)]) = i
    rw [originalPrismWord_stop_append31]
    exact hLast.1
  · change DiagonalBar.Prism.tensor (w ++ [(MatrixBar.encode a, i)]) ∈
      Homogeneous k (MatrixBar.g (k := k) (T := T)) (q + (d - 1))
    rw [originalPrismWord_tensor_append31]
    exact BarTriangular.grade_mul hW hLastGr
  · let v := DiagonalBar.Prism.ev (z.co r) m w
    let B := originalPrismNativeHomogeneousWordCoeff31 M ad p q z r m t w hW
    let θv := DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) 1 v
    have hV : decode k T v = B.val :=
      (originalPrismNativeHomogeneousWordCoeff_value31 M ad p q z r m t w hW).symm
    have hVGrade : DiagonalBar.Grade (MatrixBar.g (k := k) (T := T)) (q + p) v :=
      z.grade r m (DiagonalBar.Prism.labels w) hW
    have hA : decode k T θv = koszulSign k (q + p + 1) • B.val := by
      change decode k T (DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) 1 v) = _
      rw [DiagonalBar.theta_grade 1 hVGrade, one_mul, map_smul, hV]
    have hBack : DiagonalBar.Prism.back (source ad) (z.co r) m w' =
        MatrixBar.product k T θv (MatrixBar.encode a) :=
      originalPrismWord_back_snoc31 (source ad) (z.co r) m w (MatrixBar.encode a, i)
    calc
      _ = decode k T (MatrixBar.product k T θv (MatrixBar.encode a)) :=
        congrArg (decode k T) hBack
      _ = decode k T θv * decode k T (MatrixBar.encode a) := MatrixBar.decode_mul _ _
      _ = _ := congrArg₂ (fun x y : ordinary k I => x * y) hA (MatrixBar.read_encode a)

#print axioms originalPrismNativeWordBack31
#print axioms originalPrismNativeWordBack_read31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
