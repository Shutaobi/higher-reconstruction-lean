import HigherReconstruction.HHBarCharPairCycle
import HigherReconstruction.HHBarCharPresentation

/-! The singleton balance projected from the actual original Relative z
over source ad. Both endpoint contributions and both previous-coefficient
shear terms retain the original i→j orientation. This does not construct z. -/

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

theorem originalPrismSingletonSignedBalance31 (ad : Adapted T b)
    (p : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p)
    (r : ℕ) (i j : Bool) (a : MatrixBar.L k T) :
    let D₀ := source ad
    let σ := koszulSign k (p + 1)
    D₀.d (DiagonalBar.Prism.ev (z.co r) j [(a, i)]) =
      -(σ • DiagonalBar.Prism.ev (z.co r) j [(D₀.d a, i)]) +
        σ • D₀.mul (DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) (p + 1) a) (DiagonalBar.Prism.ev (z.co r) i []) -
        D₀.mul (DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) 1 (DiagonalBar.Prism.ev (z.co r) j [])) a -
        DiagonalBar.Prism.previous (fun n =>
          W.shear j i (DiagonalBar.Prism.ev (z.co n) j [(a, i)]) +
            σ • DiagonalBar.Prism.ev (z.co n) j [(W.shear j i a, i)]) r := by
  intro D₀ σ
  let w : DiagonalBar.Prism.Path k (Index k T) := [(a, i)]
  have hInternal : DiagonalBar.Prism.inside W false j (DiagonalBar.Prism.ev (z.co r) j) w =
      -DiagonalBar.Prism.ev (z.co r) j [(D₀.d a, i)] := by
    change DiagonalBar.Prism.inside W false j (DiagonalBar.Prism.ev (z.co r) j) [(a, i)] =
      -DiagonalBar.Prism.ev (z.co r) j [((source ad).d a, i)]
    simp [DiagonalBar.Prism.inside]
  have hShearInternal (n : ℕ) : DiagonalBar.Prism.inside W true j (DiagonalBar.Prism.ev (z.co n) j) w =
      -DiagonalBar.Prism.ev (z.co n) j [(W.shear j i a, i)] := by
    change DiagonalBar.Prism.inside W true j (DiagonalBar.Prism.ev (z.co n) j) [(a, i)] =
      -DiagonalBar.Prism.ev (z.co n) j [(W.shear j i a, i)]
    simp [DiagonalBar.Prism.inside]
  have hFront : DiagonalBar.Prism.front D₀ p (z.co r) w =
      D₀.mul (DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) (p + 1) a) (DiagonalBar.Prism.ev (z.co r) i []) := rfl
  have hBack : DiagonalBar.Prism.back D₀ (z.co r) j w =
      D₀.mul (DiagonalBar.θ (MatrixBar.g (k := k) (T := T)) 1 (DiagonalBar.Prism.ev (z.co r) j [])) a := rfl
  have hShift (n : ℕ) : DiagonalBar.Prism.shifted W p (z.co n) j w =
      W.shear j i (DiagonalBar.Prism.ev (z.co n) j [(a, i)]) +
        σ • DiagonalBar.Prism.ev (z.co n) j [(W.shear j i a, i)] := by
    calc
      _ = W.shear j i (DiagonalBar.Prism.ev (z.co n) j [(a, i)]) -
          σ • (-DiagonalBar.Prism.ev (z.co n) j [(W.shear j i a, i)]) :=
        congrArg (fun x : MatrixBar.L k T =>
          W.shear j i (DiagonalBar.Prism.ev (z.co n) j [(a, i)]) - σ • x) (hShearInternal n)
      _ = _ := by rw [smul_neg, sub_neg_eq_add]
  have hPrevious : DiagonalBar.Prism.previous (fun n => DiagonalBar.Prism.shifted W p (z.co n) j w) r =
      DiagonalBar.Prism.previous (fun n => W.shear j i (DiagonalBar.Prism.ev (z.co n) j [(a, i)]) +
        σ • DiagonalBar.Prism.ev (z.co n) j [(W.shear j i a, i)]) r :=
    congrArg (fun f : ℕ → MatrixBar.L k T => DiagonalBar.Prism.previous f r) (funext hShift)
  calc
    _ = σ • DiagonalBar.Prism.inside W false j (DiagonalBar.Prism.ev (z.co r) j) w +
        σ • DiagonalBar.Prism.front D₀ p (z.co r) w - DiagonalBar.Prism.back D₀ (z.co r) j w -
        DiagonalBar.Prism.previous (fun n => DiagonalBar.Prism.shifted W p (z.co n) j w) r := z.cocycle j w r
    _ = _ := by simp only [hInternal, smul_neg, hFront, hBack, hPrevious]

#print axioms originalPrismSingletonSignedBalance31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
