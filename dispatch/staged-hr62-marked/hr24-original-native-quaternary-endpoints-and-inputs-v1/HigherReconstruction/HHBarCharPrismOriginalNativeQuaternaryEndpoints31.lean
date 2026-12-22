import HigherReconstruction.HHBarCharPrismOriginalNativeTernaryCoeff31

/-! Exact θ endpoints of the original fixed native four-arrow word.
The inner endpoint signs do not absorb the outer front sign or the
negative back sign in the cocycle. -/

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
private theorem originalPrismQuaternaryEndpoint_decodeTheta31 (q s : ℤ) (a : space k T q) :
    decode k T (DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) s (MatrixBar.encode a)) =
      koszulSign k (s * q) • a.val := by
  have hGrade : DiagonalBar.Grade (MatrixBar.g (k := k) (T := T)) (q - 1)
      (MatrixBar.encode a) := by
    intro y hy
    change y.1 - 1 = q - 1
    exact congrArg (fun d : ℤ => d - 1) (MatrixBar.homogeneous a hy)
  have hθ : DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) s (MatrixBar.encode a) =
      koszulSign k (s * q) • MatrixBar.encode a := by
    simpa only [sub_add_cancel] using DiagonalBar.theta_grade s hGrade
  rw [hθ, map_smul, MatrixBar.read_encode]

def originalPrismNativeQuaternaryFront31
    (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ q₄ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l m s : Bool) (t : k)
    (a : (M.reduced (time m t) (time s t)).X q₁)
    (c : (M.reduced (time l t) (time m t)).X q₂)
    (e : (M.reduced (time j t) (time l t)).X q₃)
    (h : (M.reduced (time i t) (time j t)).X q₄) : (M.reduced (time i t) (time s t)).X ((p + q₁ + q₂ + q₃ + q₄ - 3) + 1) := by
  let B := originalPrismNativeTernaryCoeff31 M ad p q₂ q₃ q₄ z r i j l m t c e h
  let η := koszulSign k ((p + 1) * q₁)
  have ha : η • a.val ∈ good k T q₁ := (space k T q₁).smul_mem η a.property
  refine ⟨(η • a.val) * B.val, ?_⟩
  change (η • a.val) * B.val ∈ good k T ((p + q₁ + q₂ + q₃ + q₄ - 3) + 1)
  rw [show (p + q₁ + q₂ + q₃ + q₄ - 3) + 1 = q₁ + (p + q₂ + q₃ + q₄ - 2) by omega]
  exact good_mul ha B.property

def originalPrismNativeQuaternaryBack31
    (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ q₄ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l m s : Bool) (t : k)
    (a : (M.reduced (time m t) (time s t)).X q₁)
    (c : (M.reduced (time l t) (time m t)).X q₂)
    (e : (M.reduced (time j t) (time l t)).X q₃)
    (h : (M.reduced (time i t) (time j t)).X q₄) : (M.reduced (time i t) (time s t)).X ((p + q₁ + q₂ + q₃ + q₄ - 3) + 1) := by
  let B := originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r j l m s t a c e
  let η := koszulSign k (p + q₁ + q₂ + q₃ - 2)
  have hB : η • B.val ∈ good k T (p + q₁ + q₂ + q₃ - 2) :=
    (space k T (p + q₁ + q₂ + q₃ - 2)).smul_mem η B.property
  refine ⟨(η • B.val) * h.val, ?_⟩
  change (η • B.val) * h.val ∈ good k T ((p + q₁ + q₂ + q₃ + q₄ - 3) + 1)
  rw [show (p + q₁ + q₂ + q₃ + q₄ - 3) + 1 = (p + q₁ + q₂ + q₃ - 2) + q₄ by omega]
  exact good_mul hB h.property

theorem originalPrismNativeQuaternaryFront_read31
    (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ q₄ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l m s : Bool) (t : k)
    (a : (M.reduced (time m t) (time s t)).X q₁)
    (c : (M.reduced (time l t) (time m t)).X q₂)
    (e : (M.reduced (time j t) (time l t)).X q₃)
    (h : (M.reduced (time i t) (time j t)).X q₄) :
    decode k T (DiagonalBar.Prism.front (source ad) p (z.co r) [(MatrixBar.encode a, m), (MatrixBar.encode c, l), (MatrixBar.encode e, j), (MatrixBar.encode h, i)]) =
      (originalPrismNativeQuaternaryFront31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h).val := by
  let v := DiagonalBar.Prism.ev (z.co r) m [(MatrixBar.encode c, l), (MatrixBar.encode e, j), (MatrixBar.encode h, i)]
  let B := originalPrismNativeTernaryCoeff31 M ad p q₂ q₃ q₄ z r i j l m t c e h
  let θa := DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) (p + 1) (MatrixBar.encode a)
  have hLeft : decode k T θa = koszulSign k ((p + 1) * q₁) • a.val :=
    originalPrismQuaternaryEndpoint_decodeTheta31 q₁ (p + 1) a
  have hRight : decode k T v = B.val :=
    (originalPrismNativeTernaryCoeff_value31 M ad p q₂ q₃ q₄ z r i j l m t c e h).symm
  calc
    _ = decode k T (MatrixBar.product k T θa v) := rfl
    _ = decode k T θa * decode k T v := MatrixBar.decode_mul _ _
    _ = _ := congrArg₂ (fun u w : ordinary k I => u * w) hLeft hRight

theorem originalPrismNativeQuaternaryBack_read31
    (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ q₄ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l m s : Bool) (t : k)
    (a : (M.reduced (time m t) (time s t)).X q₁)
    (c : (M.reduced (time l t) (time m t)).X q₂)
    (e : (M.reduced (time j t) (time l t)).X q₃)
    (h : (M.reduced (time i t) (time j t)).X q₄) :
    decode k T (DiagonalBar.Prism.back (source ad) (z.co r) s [(MatrixBar.encode a, m), (MatrixBar.encode c, l), (MatrixBar.encode e, j), (MatrixBar.encode h, i)]) =
      (originalPrismNativeQuaternaryBack31 M ad p q₁ q₂ q₃ q₄ z r i j l m s t a c e h).val := by
  let nb := p + q₁ + q₂ + q₃ - 2
  let v := DiagonalBar.Prism.ev (z.co r) s [(MatrixBar.encode a, m), (MatrixBar.encode c, l), (MatrixBar.encode e, j)]
  let B := originalPrismNativeTernaryCoeff31 M ad p q₁ q₂ q₃ z r j l m s t a c e
  let θv := DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) 1 v
  have hB : MatrixBar.encode B = v :=
    originalPrismNativeTernaryCoeff_encode31 M ad p q₁ q₂ q₃ z r j l m s t a c e
  have hLeft : decode k T θv = koszulSign k nb • B.val := by
    have hθ' : decode k T (DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) 1
        (MatrixBar.encode B)) = koszulSign k nb • B.val := by
      simpa only [one_mul] using originalPrismQuaternaryEndpoint_decodeTheta31 nb 1 B
    change decode k T (DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) 1 v) = _
    rw [← hB]
    exact hθ'
  calc
    _ = decode k T (MatrixBar.product k T θv (MatrixBar.encode h)) := rfl
    _ = decode k T θv * decode k T (MatrixBar.encode h) := MatrixBar.decode_mul _ _
    _ = _ := congrArg₂ (fun u w : ordinary k I => u * w) hLeft (MatrixBar.read_encode h)

#print axioms originalPrismNativeQuaternaryFront31
#print axioms originalPrismNativeQuaternaryBack31
#print axioms originalPrismNativeQuaternaryFront_read31
#print axioms originalPrismNativeQuaternaryBack_read31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
