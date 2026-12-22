import HigherReconstruction.HHBarCharPrismOriginalSingletonInputLinear31
import HigherReconstruction.HHBarCharPrismOriginalSingletonNativeInputEncodeD31

/-! Exact current/sheared input recombination with its original negative sign, for the same frozen Relative and native field differential. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism
open scoped BigOperators

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}


/-- The two negative input terms really are the singleton on the same
native input differential. The coefficient stream and upper bound N
remain exactly the same on both sides. -/
theorem originalPrismSingletonNativeInput_cancel31 (ad : Adapted T b)
    {u₀ : End k I} (hu : u₀ ∈ Point.E (omitted0 k T) 3) (hd : wt 1 u₀)
    (p q : ℤ) (z : Relative (twistOdd ad hu hd) p)
    (N : ℕ) (i j : Bool) (t : k)
    (x : ((deform ad hu hd).reduced (time i t) (time j t)).X q) :
    let M := deform ad hu hd
    let C := M.reduced (time i t) (time j t)
    let W := twistOdd ad hu hd
    let a := MatrixBar.encode x
    let σ := koszulSign k (p + 1);
    -(σ • (∑ n ∈ Finset.range N,
        t ^ n • DiagonalBar.Prism.ev (z.co n) j [((source ad).d a, i)])) -
      t • (σ • (∑ n ∈ Finset.range N,
        t ^ n • DiagonalBar.Prism.ev (z.co n) j [(W.shear j i a, i)])) =
      -(σ • (∑ n ∈ Finset.range N,
        t ^ n • DiagonalBar.Prism.ev (z.co n) j [(MatrixBar.encode (C.d q x), i)])) := by
  intro M C W a σ
  let F := originalPrismSingletonWeightedInputLinear31 ad p z N i j t
  let A := (source ad).d a
  let B := W.shear j i a
  have hEnc : MatrixBar.encode (C.d q x) = A + t • B :=
    originalPrismSingletonNativeInput_encodeD31 ad hu hd q i j t x
  have hF : F (MatrixBar.encode (C.d q x)) = F A + t • F B := by
    calc
      _ = F (A + t • B) := congrArg (fun u : MatrixBar.L k T => F u) hEnc
      _ = F A + F (t • B) := F.map_add A (t • B)
      _ = _ := congrArg (fun u : MatrixBar.L k T => F A + u) (F.map_smul t B)
  have hNeg : -(σ • F A) - t • (σ • F B) =
      -(σ • F (MatrixBar.encode (C.d q x))) := by
    calc
      _ = -(σ • F A) - σ • (t • F B) :=
        congrArg (fun u : MatrixBar.L k T => -(σ • F A) - u) (smul_comm t σ (F B))
      _ = -(σ • (F A + t • F B)) := by simp only [smul_add, neg_add, sub_eq_add_neg]
      _ = _ := congrArg (fun u : MatrixBar.L k T => -(σ • u)) hF.symm
  simpa only [F, originalPrismSingletonWeightedInputLinear_apply31] using hNeg

#print axioms originalPrismSingletonNativeInput_cancel31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
