import HigherReconstruction.HHBarCharPairCycle
import HigherReconstruction.HHBarCharPresentation
import HigherReconstruction.HHBarCharPolyQuasi

/-! Read one coefficient of the *existing* frozen relative cocycle z
on the actual original reduced Hom(i,j) in a legal field fibre.
The graph letter uses the original encode and the output uses decode.
This is not a construction of Relative from a native Taylor family. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

private theorem originalPrismSingletonCoeff_tensor31 (u : MatrixBar.L k T) (i : Bool) :
    tensor [(u, i)] = letter u :=
  (tensor_cons u i []).trans (mul_one (letter u))

variable [CharZero k]

/-- The input labels i,j and the output Hom are the actual original
reduced field fibres at (time i t,time j t), with raw degree p+q. -/
def originalPrismSingletonNativeCoeff31 (M : Omission T b) (ad : Adapted T b)
    (p q : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (r : ℕ) (i j : Bool) (t : k) (x : (M.reduced (time i t) (time j t)).X q) :
    (M.reduced (time i t) (time j t)).X (p + q) := by
  let x₀ : space k T q := x
  let u := MatrixBar.encode x₀
  let w : DiagonalBar.Prism.Path k (Index k T) := [(u, i)]
  have hLetter : letter u ∈ Homogeneous k (MatrixBar.g (k := k) (T := T)) (q - 1) := by
    apply BarTriangular.letter_grade
    intro a ha
    change a.1 - 1 = q - 1
    exact congrArg (fun n : ℤ => n - 1) (MatrixBar.homogeneous x₀ ha)
  have hTensor : tensor w = letter u := originalPrismSingletonCoeff_tensor31 u i
  have hWord : tensor w ∈ Homogeneous k (MatrixBar.g (k := k) (T := T)) (q - 1) :=
    hTensor.symm ▸ hLetter
  have hOutput : DiagonalBar.Grade (MatrixBar.g (k := k) (T := T)) ((q - 1) + p)
      (ev (z.co r) j w) := z.grade r j (labels w) hWord
  refine ⟨decode k T (ev (z.co r) j w), ?_⟩
  change decode k T (ev (z.co r) j w) ∈ good k T (p + q)
  apply MatrixBar.decode_degree
  intro a ha
  have e := hOutput a ha
  change a.1 - 1 = (q - 1) + p at e
  omega

theorem originalPrismSingletonNativeCoeff_value31 (M : Omission T b) (ad : Adapted T b)
    (p q : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (r : ℕ) (i j : Bool) (t : k) (x : (M.reduced (time i t) (time j t)).X q) :
    (originalPrismSingletonNativeCoeff31 M ad p q z r i j t x).val =
      decode k T (ev (z.co r) j [(MatrixBar.encode x, i)]) := rfl

/-- Each monochrome uses z's original restriction, with its original
selected singleton letter, not a substitute cochain. -/
theorem originalPrismSingletonNativeCoeff_mono31 (M : Omission T b) (ad : Adapted T b)
    (p q : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (r : ℕ) (i : Bool) (t : k) (x : (M.reduced (time i t) (time i t)).X q) :
    (originalPrismSingletonNativeCoeff31 M ad p q z r i i t x).val =
      decode k T (DiagonalBar.symbol (z.restriction i r) (letter (MatrixBar.encode x))) := by
  let v := MatrixBar.encode x
  have hm : Mono i [(v, i)] := by
    intro c hc
    simp only [List.mem_singleton] at hc
    subst c
    rfl
  have hMono := congrArg (decode k T) (z.agrees i r [(v, i)] hm)
  have hTensor := congrArg
    (fun w : DiagonalBar.V k (Index k T) => decode k T (DiagonalBar.symbol (z.restriction i r) w))
    (originalPrismSingletonCoeff_tensor31 v i)
  exact (originalPrismSingletonNativeCoeff_value31 M ad p q z r i i t x).trans
    (hMono.trans hTensor)

/-- The same decoded value in the full fibre is given by the existing
inclusion, not by an independently chosen full Taylor component. -/
theorem originalPrismSingletonNativeCoeff_inclusion_value31 (M : Omission T b) (ad : Adapted T b)
    (p q : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (r : ℕ) (i j : Bool) (t : k) (x : (M.reduced (time i t) (time j t)).X q) :
    ((M.inclusion (time i t) (time j t)).app (p + q)
      (originalPrismSingletonNativeCoeff31 M ad p q z r i j t x)).val =
      decode k T (ev (z.co r) j [(MatrixBar.encode x, i)]) :=
  originalPrismSingletonNativeCoeff_value31 M ad p q z r i j t x

#print axioms originalPrismSingletonNativeCoeff31
#print axioms originalPrismSingletonNativeCoeff_value31
#print axioms originalPrismSingletonNativeCoeff_mono31
#print axioms originalPrismSingletonNativeCoeff_inclusion_value31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
