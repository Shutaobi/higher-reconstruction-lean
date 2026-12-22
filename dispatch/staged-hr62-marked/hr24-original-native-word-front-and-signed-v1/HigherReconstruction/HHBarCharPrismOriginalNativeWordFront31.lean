import HigherReconstruction.HHBarCharPrismOriginalNativeHomogeneousWordCoeff31
import HigherReconstruction.HHBarCharPrismOriginalNativeWordCons31

/-! Native external left face on the original target-first cons path.
The suffix coefficient is the given Relative's literal evaluation,
not a chosen Hochschild lift or a new family. -/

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


omit [CharZero k] in
theorem originalPrismNativeWordThetaValue31 (d u : ℤ) (x : space k T d) :
    decode k T (DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) u (MatrixBar.encode x)) =
      koszulSign k (u * d) • x.val := by
  have hGrade : DiagonalBar.Grade (MatrixBar.g (k := k) (T := T)) (d - 1)
      (MatrixBar.encode x) := by
    intro y hy
    change y.1 - 1 = d - 1
    exact congrArg (fun n : ℤ => n - 1) (MatrixBar.homogeneous x hy)
  have hθ : DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) u (MatrixBar.encode x) =
      koszulSign k (u * d) • MatrixBar.encode x := by
    simpa only [sub_add_cancel] using DiagonalBar.theta_grade u hGrade
  rw [hθ, map_smul, MatrixBar.read_encode]

def originalPrismNativeWordFront31
    (M : Omission T b) (ad : Adapted T b) (p d q : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (j m : Bool) (t : k) (a : (M.reduced (time j t) (time m t)).X d)
    (w : DiagonalBar.Prism.Path k (Index k T))
    (hW : DiagonalBar.Prism.tensor w ∈ Homogeneous k (MatrixBar.g (k := k) (T := T)) q) :
    (M.reduced (time (DiagonalBar.Prism.stop m ((MatrixBar.encode a, j) :: w)) t) (time m t)).X
      ((d - 1) + q + p + 1 + 1) := by
  let B := originalPrismNativeHomogeneousWordCoeff31 M ad p q z r j t w hW
  let s := koszulSign k ((p + 1) * d)
  have ha : s • a.val ∈ good k T d := (space k T d).smul_mem s a.property
  refine ⟨(s • a.val) * B.val, ?_⟩
  change (s • a.val) * B.val ∈ good k T ((d - 1) + q + p + 1 + 1)
  rw [show (d - 1) + q + p + 1 + 1 = d + (q + p + 1) by omega]
  exact good_mul ha B.property

theorem originalPrismNativeWordFront_read31
    (M : Omission T b) (ad : Adapted T b) (p d q : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (j m : Bool) (t : k) (a : (M.reduced (time j t) (time m t)).X d)
    (w : DiagonalBar.Prism.Path k (Index k T))
    (hW : DiagonalBar.Prism.tensor w ∈ Homogeneous k (MatrixBar.g (k := k) (T := T)) q) :
    let w' := (MatrixBar.encode a, j) :: w
    DiagonalBar.Prism.stop m w' = DiagonalBar.Prism.stop j w ∧
      DiagonalBar.Prism.tensor w' ∈ Homogeneous k (MatrixBar.g (k := k) (T := T)) ((d - 1) + q) ∧
      decode k T (DiagonalBar.Prism.front (source ad) p (z.co r) w') =
        (originalPrismNativeWordFront31 M ad p d q z r j m t a w hW).val := by
  intro w'
  obtain ⟨hStop, hGrade⟩ := originalPrismNativeWordCons_grade_stop31 M d q
    (DiagonalBar.Prism.stop j w) j m t a w rfl hW
  refine ⟨hStop, hGrade, ?_⟩
  let v := DiagonalBar.Prism.ev (z.co r) j w
  let B := originalPrismNativeHomogeneousWordCoeff31 M ad p q z r j t w hW
  let θa := DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) (p + 1) (MatrixBar.encode a)
  have hA : decode k T θa = koszulSign k ((p + 1) * d) • a.val :=
    originalPrismNativeWordThetaValue31 d (p + 1) a
  have hB : decode k T v = B.val :=
    (originalPrismNativeHomogeneousWordCoeff_value31 M ad p q z r j t w hW).symm
  calc
    _ = decode k T (MatrixBar.product k T θa v) := rfl
    _ = decode k T θa * decode k T v := MatrixBar.decode_mul _ _
    _ = _ := congrArg₂ (fun x y : ordinary k I => x * y) hA hB

#print axioms originalPrismNativeWordThetaValue31
#print axioms originalPrismNativeWordFront31
#print axioms originalPrismNativeWordFront_read31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
