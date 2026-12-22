import HigherReconstruction.HHBarCharMatrixPath
import HigherReconstruction.HHBarCharPairCycle

/-! Linearity of both actual slots of the signed input shear.  The
output is evaluated by the same original coefficient at [j,i]. -/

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

private def originalPrismPairWithLetterMaps31
    (f : DiagonalBar.V k (Index k T) →ₗ[k] MatrixBar.L k T)
    (A B : MatrixBar.L k T →ₗ[k] MatrixBar.L k T) :
    MatrixBar.L k T →ₗ[k] MatrixBar.L k T →ₗ[k] MatrixBar.L k T :=
  LinearMap.mk₂ k (fun y v => f (BarTriangular.letter (A y) * BarTriangular.letter (B v)))
    (fun y y' v => by simp only [map_add, add_mul])
    (fun a y v => by simp only [map_smul, smul_mul_assoc])
    (fun y v v' => by simp only [map_add, mul_add])
    (fun a y v => by simp only [map_smul, mul_smul_comm])

variable [CharZero k]

private def originalPrismShearedLetterLinear31 (ad : Adapted T b)
    (W : DiagonalBar.Prism.Odd (source ad)) (i j : Bool) :
    MatrixBar.L k T →ₗ[k] MatrixBar.L k T :=
  (source ad).mul (W.active i) -
    ((source ad).mul.flip (W.active j)).comp
      (DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) 1)

def originalPrismBinaryInputShearLinear31 (ad : Adapted T b) (p : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p) (r : ℕ) (i j l : Bool) :
    MatrixBar.L k T →ₗ[k] MatrixBar.L k T →ₗ[k] MatrixBar.L k T :=
  let f := z.co r l [j, i]
  koszulSign k (p + 1) •
    (originalPrismPairWithLetterMaps31 f (originalPrismShearedLetterLinear31 ad W l j)
      LinearMap.id +
     originalPrismPairWithLetterMaps31 f (-(DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) 1))
       (originalPrismShearedLetterLinear31 ad W j i))

theorem originalPrismBinaryInputShearLinear_apply31 (ad : Adapted T b) (p : ℤ)
    {W : DiagonalBar.Prism.Odd (source ad)} (z : DiagonalBar.Prism.Relative W p) (r : ℕ) (i j l : Bool)
    (a c : MatrixBar.L k T) :
    originalPrismBinaryInputShearLinear31 ad p z r i j l a c =
      koszulSign k (p + 1) • (z.co r l [j, i])
        (BarTriangular.letter (W.shear l j a) * BarTriangular.letter c +
          BarTriangular.letter (parityX (MatrixBar.g (k := k) (T := T)) a) *
            BarTriangular.letter (W.shear j i c)) := by
  change koszulSign k (p + 1) •
    ((z.co r l [j, i]) (BarTriangular.letter (W.shear l j a) * BarTriangular.letter c) +
      (z.co r l [j, i]) (BarTriangular.letter
        (parityX (MatrixBar.g (k := k) (T := T)) a) * BarTriangular.letter (W.shear j i c))) = _
  rw [map_add]

#print axioms originalPrismBinaryInputShearLinear31
#print axioms originalPrismBinaryInputShearLinear_apply31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
