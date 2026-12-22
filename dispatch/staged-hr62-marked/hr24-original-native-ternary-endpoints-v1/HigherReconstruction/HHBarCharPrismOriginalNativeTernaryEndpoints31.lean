import HigherReconstruction.HHBarCharPrismOriginalNativeBinaryCoeff31

/-! The original two endpoints of the fixed target-first ternary.
Each is a signed product in the same native Hom C_{i,m}, now in the
output differential degree. The internal endpoint signs are not the
separate outer front sign or the negative back sign. -/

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
private theorem originalPrismTernaryEndpoint_decodeTheta31 (q s : ℤ) (a : space k T q) :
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

def originalPrismNativeTernaryFront31
    (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : (M.reduced (time l t) (time m t)).X q₁)
    (c : (M.reduced (time j t) (time l t)).X q₂)
    (e : (M.reduced (time i t) (time j t)).X q₃) : (M.reduced (time i t) (time m t)).X ((p + q₁ + q₂ + q₃ - 2) + 1) := by
  let B := originalPrismNativeBinaryCoeff31 M ad p q₂ q₃ z r i j l t c e
  let s := koszulSign k ((p + 1) * q₁)
  have ha : s • a.val ∈ good k T q₁ := (space k T q₁).smul_mem s a.property
  refine ⟨(s • a.val) * B.val, ?_⟩
  change (s • a.val) * B.val ∈ good k T ((p + q₁ + q₂ + q₃ - 2) + 1)
  rw [show (p + q₁ + q₂ + q₃ - 2) + 1 = q₁ + (p + q₂ + q₃ - 1) by omega]
  exact good_mul ha B.property

def originalPrismNativeTernaryBack31
    (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : (M.reduced (time l t) (time m t)).X q₁)
    (c : (M.reduced (time j t) (time l t)).X q₂)
    (e : (M.reduced (time i t) (time j t)).X q₃) : (M.reduced (time i t) (time m t)).X ((p + q₁ + q₂ + q₃ - 2) + 1) := by
  let B := originalPrismNativeBinaryCoeff31 M ad p q₁ q₂ z r j l m t a c
  let s := koszulSign k (p + q₁ + q₂ - 1)
  have hB : s • B.val ∈ good k T (p + q₁ + q₂ - 1) :=
    (space k T (p + q₁ + q₂ - 1)).smul_mem s B.property
  refine ⟨(s • B.val) * e.val, ?_⟩
  change (s • B.val) * e.val ∈ good k T ((p + q₁ + q₂ + q₃ - 2) + 1)
  rw [show (p + q₁ + q₂ + q₃ - 2) + 1 = (p + q₁ + q₂ - 1) + q₃ by omega]
  exact good_mul hB e.property

theorem originalPrismNativeTernaryFront_read31
    (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : (M.reduced (time l t) (time m t)).X q₁)
    (c : (M.reduced (time j t) (time l t)).X q₂)
    (e : (M.reduced (time i t) (time j t)).X q₃) :
    decode k T (DiagonalBar.Prism.front (source ad) p (z.co r)
      [(MatrixBar.encode a, l), (MatrixBar.encode c, j), (MatrixBar.encode e, i)]) =
      (originalPrismNativeTernaryFront31 M ad p q₁ q₂ q₃ z r i j l m t a c e).val := by
  let v := DiagonalBar.Prism.ev (z.co r) l [(MatrixBar.encode c, j), (MatrixBar.encode e, i)]
  let B := originalPrismNativeBinaryCoeff31 M ad p q₂ q₃ z r i j l t c e
  let θa := DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) (p + 1) (MatrixBar.encode a)
  have hLeft : decode k T θa = koszulSign k ((p + 1) * q₁) • a.val :=
    originalPrismTernaryEndpoint_decodeTheta31 q₁ (p + 1) a
  have hRight : decode k T v = B.val :=
    (originalPrismNativeBinaryCoeff_value31 M ad p q₂ q₃ z r i j l t c e).symm
  calc
    _ = decode k T (MatrixBar.product k T θa v) := rfl
    _ = decode k T θa * decode k T v := MatrixBar.decode_mul _ _
    _ = _ := congrArg₂ (fun u w : ordinary k I => u * w) hLeft hRight

theorem originalPrismNativeTernaryBack_read31
    (M : Omission T b) (ad : Adapted T b)
    (p q₁ q₂ q₃ : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p)
    (r : ℕ) (i j l m : Bool) (t : k)
    (a : (M.reduced (time l t) (time m t)).X q₁)
    (c : (M.reduced (time j t) (time l t)).X q₂)
    (e : (M.reduced (time i t) (time j t)).X q₃) :
    decode k T (DiagonalBar.Prism.back (source ad) (z.co r) m
      [(MatrixBar.encode a, l), (MatrixBar.encode c, j), (MatrixBar.encode e, i)]) =
      (originalPrismNativeTernaryBack31 M ad p q₁ q₂ q₃ z r i j l m t a c e).val := by
  let n := p + q₁ + q₂ - 1
  let v := DiagonalBar.Prism.ev (z.co r) m [(MatrixBar.encode a, l), (MatrixBar.encode c, j)]
  let B := originalPrismNativeBinaryCoeff31 M ad p q₁ q₂ z r j l m t a c
  let θv := DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) 1 v
  have hB : MatrixBar.encode B = v :=
    originalPrismNativeBinaryCoeff_encode31 M ad p q₁ q₂ z r j l m t a c
  have hLeft : decode k T θv = koszulSign k n • B.val := by
    have hθ' : decode k T (DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) 1
        (MatrixBar.encode B)) = koszulSign k n • B.val := by
      simpa only [one_mul] using originalPrismTernaryEndpoint_decodeTheta31 n 1 B
    change decode k T (DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) 1 v) = _
    rw [← hB]
    exact hθ'
  calc
    _ = decode k T (MatrixBar.product k T θv (MatrixBar.encode e)) := rfl
    _ = decode k T θv * decode k T (MatrixBar.encode e) := MatrixBar.decode_mul _ _
    _ = _ := congrArg₂ (fun u w : ordinary k I => u * w) hLeft (MatrixBar.read_encode e)

#print axioms originalPrismNativeTernaryFront31
#print axioms originalPrismNativeTernaryBack31
#print axioms originalPrismNativeTernaryFront_read31
#print axioms originalPrismNativeTernaryBack_read31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
