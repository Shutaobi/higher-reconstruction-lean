import HigherReconstruction.HHBarCharPairCycle
import HigherReconstruction.HHBarCharPresentation
import HigherReconstruction.HHBarCharPolyQuasi

/-! The two endpoint products of the original singleton, decoded on its
actual native reduced field-fibre input. Both use the same Relative z
and its own arity-zero coefficients. No new full Taylor is chosen. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

theorem originalPrismSingletonNative_front_product31 (M : Omission T b) (ad : Adapted T b)
    (p q : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (r : ℕ) (i j : Bool) (t : k) (x : (M.reduced (time i t) (time j t)).X q) :
    decode k T (DiagonalBar.Prism.front (source ad) p (z.co r) [(MatrixBar.encode x, i)]) =
      (koszulSign k ((p + 1) * q) • x.val) *
        decode k T (DiagonalBar.Prism.ev (z.co r) i []) := by
  let a := MatrixBar.encode x
  let c := DiagonalBar.Prism.ev (z.co r) i []
  let g₀ := MatrixBar.g (k := k) (T := T)
  let σ := koszulSign k ((p + 1) * q)
  have ha : DiagonalBar.Grade g₀ (q - 1) a := by
    intro y hy
    change y.1 - 1 = q - 1
    exact congrArg (fun n : ℤ => n - 1) (MatrixBar.homogeneous x hy)
  have hTheta : DiagonalBar.θ g₀ (p + 1) a = σ • a := by
    simpa only [sub_add_cancel] using DiagonalBar.theta_grade (p + 1) ha
  have hDecode : decode k T (DiagonalBar.θ g₀ (p + 1) a) = σ • x.val := by
    calc
      _ = decode k T (σ • a) := congrArg (decode k T) hTheta
      _ = σ • decode k T a := (decode k T).map_smul σ a
      _ = _ := congrArg (fun u : ordinary k I => σ • u) (MatrixBar.read_encode x)
  calc
    _ = decode k T (MatrixBar.product k T (DiagonalBar.θ g₀ (p + 1) a) c) := rfl
    _ = decode k T (DiagonalBar.θ g₀ (p + 1) a) * decode k T c := MatrixBar.decode_mul _ _
    _ = _ := congrArg (fun u : ordinary k I => u * decode k T c) hDecode

theorem originalPrismSingletonNative_back_product31 (M : Omission T b) (ad : Adapted T b)
    (p q : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (r : ℕ) (i j : Bool) (t : k) (x : (M.reduced (time i t) (time j t)).X q) :
    decode k T (DiagonalBar.Prism.back (source ad) (z.co r) j [(MatrixBar.encode x, i)]) =
      (koszulSign k (p + 1) • decode k T (DiagonalBar.Prism.ev (z.co r) j [])) *
        x.val := by
  let a := MatrixBar.encode x
  let c := DiagonalBar.Prism.ev (z.co r) j []
  let g₀ := MatrixBar.g (k := k) (T := T)
  let σ := koszulSign k (p + 1)
  have hOne : DiagonalBar.Prism.tensor ([] : DiagonalBar.Prism.Path k (Index k T)) ∈
      Homogeneous k g₀ 0 := by
    rw [show DiagonalBar.Prism.tensor ([] : DiagonalBar.Prism.Path k (Index k T)) =
      (1 : DiagonalBar.V k (Index k T)) from rfl, ← BarTriangular.word_nil]
    exact BarTriangular.word_grade (k := k) g₀ []
  have hc : DiagonalBar.Grade g₀ p c := by
    have h := z.grade r j [] hOne
    change DiagonalBar.Grade g₀ (0 + p) c at h
    simpa only [zero_add] using h
  have hTheta : DiagonalBar.θ g₀ 1 c = σ • c := by
    simpa only [one_mul] using DiagonalBar.theta_grade 1 hc
  have hDecode : decode k T (DiagonalBar.θ g₀ 1 c) = σ • decode k T c :=
    (congrArg (decode k T) hTheta).trans ((decode k T).map_smul σ c)
  calc
    _ = decode k T (MatrixBar.product k T (DiagonalBar.θ g₀ 1 c) a) := rfl
    _ = decode k T (DiagonalBar.θ g₀ 1 c) * decode k T a := MatrixBar.decode_mul _ _
    _ = _ := congrArg₂ (fun u v : ordinary k I => u * v) hDecode (MatrixBar.read_encode x)

#print axioms originalPrismSingletonNative_front_product31
#print axioms originalPrismSingletonNative_back_product31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
