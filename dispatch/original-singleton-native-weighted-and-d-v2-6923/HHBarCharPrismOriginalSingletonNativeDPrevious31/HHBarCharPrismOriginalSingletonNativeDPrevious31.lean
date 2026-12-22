import HigherReconstruction.HHBarCharPrismOriginalSingletonNativeWeighted31
import HigherReconstruction.HHBarCharMatrixPath

/-! The genuine native fibre output differential and the previous-coefficient correction, on the same Relative z and literal original deformation. No whole Hochschild or converse comparison. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism
open scoped BigOperators

universe u v w
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}


variable [CharZero k]

/-- MatrixPath's actual fibre differential absorbs the output shear and
leaves the input shear under the indicated negative sign. This is just
the finite previous-coefficient transport on the actual native output. -/
theorem originalPrismSingletonNativeD_previous31 (ad : Adapted T b)
    {u₀ : End k I} (hu : u₀ ∈ Point.E (omitted0 k T) 3) (hd : wt 1 u₀)
    (p q : ℤ) (z : Relative (twistOdd ad hu hd) p)
    (N : ℕ) (i j : Bool) (t : k)
    (x : ((deform ad hu hd).reduced (time i t) (time j t)).X q) :
    let M := deform ad hu hd
    let W := twistOdd ad hu hd
    let a := MatrixBar.encode x
    let σ := koszulSign k (p + 1)
    ((M.reduced (time i t) (time j t)).d (p + q)
      (originalPrismSingletonNativeWeighted31 M ad p q z N i j t x)).val =
      decode k T ((∑ n ∈ Finset.range N,
        t ^ n • (source ad).d (DiagonalBar.Prism.ev (z.co n) j [(a, i)])) +
        (∑ r ∈ Finset.range (N + 1), t ^ r • DiagonalBar.Prism.previous
          (fun n => DiagonalBar.Prism.shifted W p (z.co n) j [(a, i)]) r) -
        t • (σ • originalPrismSingletonWeighted31 ad p z N i j t (W.shear j i a))) := by
  intro M W a σ
  let y := originalPrismSingletonNativeWeighted31 M ad p q z N i j t x
  let B := originalPrismSingletonWeighted31 ad p z N i j t a
  let DB := ∑ n ∈ Finset.range N,
    t ^ n • (source ad).d (DiagonalBar.Prism.ev (z.co n) j [(a, i)])
  let P₀ := ∑ r ∈ Finset.range (N + 1), t ^ r • DiagonalBar.Prism.previous
    (fun n => DiagonalBar.Prism.shifted W p (z.co n) j [(a, i)]) r
  let I₀ := t • (σ • originalPrismSingletonWeighted31 ad p z N i j t (W.shear j i a))
  have hy : y.val = decode k T B :=
    originalPrismSingletonNativeWeighted_value31 M ad p q z N i j t x
  have hY : y.val ∈ good k T (p + q) := y.property
  have hMem : decode k T B ∈ good k T (p + q) :=
    (congrArg (fun y₀ : ordinary k I => y₀ ∈ good k T (p + q)) hy).mp hY
  have hGrade : DiagonalBar.Grade (MatrixBar.g (k := k) (T := T)) (p + q - 1) B := by
    intro k₀ hk₀
    change k₀.1 - 1 = p + q - 1
    exact congrArg (fun j₀ : ℤ => j₀ - 1) ((MatrixBar.iff_degree.mp hMem) k₀ hk₀)
  have hActualD : M.df (time i t) (time j t) (decode k T B) =
      decode k T ((source ad).d B + t • W.shear j i B) :=
    MatrixBar.differential ad hu hd i j t hGrade
  have hD : (source ad).d B = DB := by
    change (source ad).d (∑ n ∈ Finset.range N,
      t ^ n • DiagonalBar.Prism.ev (z.co n) j [(a, i)]) =
      ∑ n ∈ Finset.range N, t ^ n • (source ad).d (DiagonalBar.Prism.ev (z.co n) j [(a, i)])
    simp only [map_sum, map_smul]
  have hPrev : P₀ = t • W.shear j i B + I₀ :=
    originalPrismSingletonPrevious_recombine31 ad p z N i j t a
  have hJoin : (source ad).d B + t • W.shear j i B = DB + P₀ - I₀ := by
    rw [hD, hPrev, ← add_assoc, add_sub_cancel_right]
  calc
    _ = M.df (time i t) (time j t) y.val := rfl
    _ = M.df (time i t) (time j t) (decode k T B) :=
      congrArg (fun v₀ : ordinary k I => M.df (time i t) (time j t) v₀) hy
    _ = _ := hActualD.trans (congrArg (decode k T) hJoin)

#print axioms originalPrismSingletonNativeD_previous31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
