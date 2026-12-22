import HigherReconstruction.HHBarCharPrismOriginalBinaryFace31
import HigherReconstruction.HHBarCharPrismOriginalSingletonNativeInputEncodeD31

/-! On the original ordered pair, the constant inner faces and the two
input shears are exactly the two native fibre differentials and the
unchanged constant adjacent multiplication. This does not absorb the
output shear, either endpoint, or a previous coefficient. -/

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

theorem originalPrismNativeBinaryInside_inputDifferential31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time j t) (time l t)).X q₁)
    (c : ((deform ad hx hw).reduced (time i t) (time j t)).X q₂) :
    let M := deform ad hx hw
    let W := twistOdd ad hx hw
    let D₀ := source ad
    let g₀ := MatrixBar.g (k := k) (T := T)
    let a₀ := MatrixBar.encode a
    let c₀ := MatrixBar.encode c
    let da := MatrixBar.encode ((M.reduced (time j t) (time l t)).d q₁ a)
    let dc := MatrixBar.encode ((M.reduced (time i t) (time j t)).d q₂ c)
    let w : DiagonalBar.Prism.Path k (Index k T) := [(a₀, j), (c₀, i)]
    let F := z.co r
    DiagonalBar.Prism.inside W false l (DiagonalBar.Prism.ev F l) w +
        t • DiagonalBar.Prism.inside W true l (DiagonalBar.Prism.ev F l) w =
      -DiagonalBar.Prism.ev F l [(da, j), (c₀, i)] +
        DiagonalBar.Prism.ev F l [(D₀.mul (parityX g₀ a₀) c₀, i)] -
        DiagonalBar.Prism.ev F l [(parityX g₀ a₀, j), (dc, i)] := by
  intro M W D₀ g₀ a₀ c₀ da dc w F
  have hDa : da = D₀.d a₀ + t • W.shear l j a₀ :=
    originalPrismSingletonNativeInput_encodeD31 ad hx hw q₁ j l t a
  have hDc : dc = D₀.d c₀ + t • W.shear j i c₀ :=
    originalPrismSingletonNativeInput_encodeD31 ad hx hw q₂ i j t c
  have hEv (y v : MatrixBar.L k T) :
      DiagonalBar.Prism.ev F l [(y, j), (v, i)] =
        (F l [j, i]) (BarTriangular.letter y * BarTriangular.letter v) := by
    change (F l [j, i]) (BarTriangular.letter y *
        (BarTriangular.letter v * (1 : DiagonalBar.V k (Index k T)))) = _
    rw [mul_one]
  have hFirst :
      DiagonalBar.Prism.ev F l [(da, j), (c₀, i)] =
        DiagonalBar.Prism.ev F l [(D₀.d a₀, j), (c₀, i)] +
          t • DiagonalBar.Prism.ev F l [(W.shear l j a₀, j), (c₀, i)] := by
    rw [hDa]
    simp only [hEv, map_add, map_smul, add_mul, smul_mul_assoc]
  have hSecond :
      DiagonalBar.Prism.ev F l [(parityX g₀ a₀, j), (dc, i)] =
        DiagonalBar.Prism.ev F l [(parityX g₀ a₀, j), (D₀.d c₀, i)] +
          t • DiagonalBar.Prism.ev F l [(parityX g₀ a₀, j), (W.shear j i c₀, i)] := by
    rw [hDc]
    simp only [hEv, map_add, map_smul, mul_add, mul_smul_comm]
  change DiagonalBar.Prism.inside W false l (DiagonalBar.Prism.ev F l) [(a₀, j), (c₀, i)] +
      t • DiagonalBar.Prism.inside W true l (DiagonalBar.Prism.ev F l) [(a₀, j), (c₀, i)] = _
  rw [originalPrism_inside_pair_constant31 W F i j l a₀ c₀,
      originalPrism_inside_pair_deformation31 W F i j l a₀ c₀, hFirst, hSecond]
  simp only [smul_sub, smul_neg]
  abel

#print axioms originalPrismNativeBinaryInside_inputDifferential31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
