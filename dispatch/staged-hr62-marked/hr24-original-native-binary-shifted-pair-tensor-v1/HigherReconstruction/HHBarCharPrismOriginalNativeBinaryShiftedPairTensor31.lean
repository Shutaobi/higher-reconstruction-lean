import HigherReconstruction.HHBarCharMatrixPath
import HigherReconstruction.HHBarCharPrismOriginalBinaryFace31

/-! The original t-linear shifted term on one actual native ordered
pair. The input shear stays in the two original slots, with the
suspended sign on the first slot when the second is hit. The output
shear is at the original target/source. There is no middle contraction
in this term and no cutoff. -/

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

theorem originalPrismNativeBinaryShifted_pairTensor31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ : ℤ) (z : Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time j t) (time l t)).X q₁)
    (c : ((deform ad hx hw).reduced (time i t) (time j t)).X q₂) :
    let W := twistOdd ad hx hw
    let σ := koszulSign k (p + 1)
    let g₀ := MatrixBar.g (k := k) (T := T)
    let a₀ := MatrixBar.encode a
    let c₀ := MatrixBar.encode c
    let w : DiagonalBar.Prism.Path k (Index k T) := [(a₀, j), (c₀, i)]
    let f := z.co r l [j, i]
    DiagonalBar.Prism.shifted W p (z.co r) l w =
      W.shear l i (f (BarTriangular.letter a₀ * BarTriangular.letter c₀)) +
      σ • f (BarTriangular.letter (W.shear l j a₀) * BarTriangular.letter c₀ +
        BarTriangular.letter (parityX g₀ a₀) * BarTriangular.letter (W.shear j i c₀)) := by
  intro W σ g₀ a₀ c₀ w f
  have hInside :
      DiagonalBar.Prism.inside W true l (DiagonalBar.Prism.ev (z.co r) l) w =
        -DiagonalBar.Prism.ev (z.co r) l [(W.shear l j a₀, j), (c₀, i)] -
          DiagonalBar.Prism.ev (z.co r) l [(parityX g₀ a₀, j), (W.shear j i c₀, i)] :=
    originalPrism_inside_pair_deformation31 W (z.co r) i j l a₀ c₀
  have hEval (y v : MatrixBar.L k T) :
      DiagonalBar.Prism.ev (z.co r) l [(y, j), (v, i)] =
        f (BarTriangular.letter y * BarTriangular.letter v) := by
    change f (BarTriangular.letter y *
        (BarTriangular.letter v * (1 : DiagonalBar.V k (Index k T)))) = _
    rw [mul_one]
  change W.shear l i (DiagonalBar.Prism.ev (z.co r) l [(a₀, j), (c₀, i)]) -
    σ • DiagonalBar.Prism.inside W true l (DiagonalBar.Prism.ev (z.co r) l) w = _
  rw [hInside]
  simp only [hEval, map_add, smul_add, smul_sub, smul_neg] <;> abel

#print axioms originalPrismNativeBinaryShifted_pairTensor31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
