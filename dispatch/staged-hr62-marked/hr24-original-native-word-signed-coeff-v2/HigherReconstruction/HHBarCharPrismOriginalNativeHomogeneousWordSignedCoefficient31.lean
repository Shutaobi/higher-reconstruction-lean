import HigherReconstruction.HHBarCharPrismOriginalNativeHomogeneousWordCoeff31
import HigherReconstruction.HHBarCharPrismOriginalSingletonNativeInputEncodeD31

/-! One coefficient on a fixed original homogeneous tagged word.
Only the output differential has been read as a native fibre map here;
the right side retains the actual raw inner and exterior terms.
The previous coefficient is not specialized at zero or discarded. -/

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


theorem originalPrismNativeHomogeneousWordSignedCoefficient31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i : Bool) (t : k) (w : DiagonalBar.Prism.Path k (Index k T))
    (hW : DiagonalBar.Prism.tensor w ∈ Homogeneous k (MatrixBar.g (k := k) (T := T)) q) :
    let W := twistOdd ad hx hw
    let M := deform ad hx hw
    let C := M.reduced (time (DiagonalBar.Prism.stop i w) t) (time i t)
    let n := q + p + 1
    let σ := koszulSign k (p + 1)
    let U := originalPrismNativeHomogeneousWordCoeff31 M ad p q z r i t w hW
    let f := fun d : ℕ => DiagonalBar.Prism.shifted W p (z.co d) i w
    (C.d n U).val =
      σ • decode k T (DiagonalBar.Prism.inside W false i (DiagonalBar.Prism.ev (z.co r) i) w +
        t • DiagonalBar.Prism.inside W true i (DiagonalBar.Prism.ev (z.co r) i) w) +
      σ • decode k T (DiagonalBar.Prism.front (source ad) p (z.co r) w) -
      decode k T (DiagonalBar.Prism.back (source ad) (z.co r) i w) -
      decode k T (DiagonalBar.Prism.previous f r) + t • decode k T (f r) := by
  intro W M C n σ U f
  let F := z.co r
  let v := DiagonalBar.Prism.ev F i w
  let S := W.shear i (DiagonalBar.Prism.stop i w) v
  let I₀ := DiagonalBar.Prism.inside W false i (DiagonalBar.Prism.ev F i) w
  let I₁ := DiagonalBar.Prism.inside W true i (DiagonalBar.Prism.ev F i) w
  let A := DiagonalBar.Prism.front (source ad) p F w
  let B := DiagonalBar.Prism.back (source ad) F i w
  let P := DiagonalBar.Prism.previous f r
  have hU : MatrixBar.encode U = v :=
    originalPrismNativeHomogeneousWordCoeff_encode31 M ad p q z r i t w hW
  have hEnc : MatrixBar.encode (C.d n U) =
      (source ad).d (MatrixBar.encode U) + t • W.shear i (DiagonalBar.Prism.stop i w) (MatrixBar.encode U) :=
    originalPrismSingletonNativeInput_encodeD31 ad hx hw n (DiagonalBar.Prism.stop i w) i t U
  have hD : (C.d n U).val = decode k T ((source ad).d v + t • S) := by
    rw [hU] at hEnc
    exact (MatrixBar.read_encode (C.d n U)).symm.trans (congrArg (decode k T) hEnc)
  have hZ : (source ad).d v = σ • I₀ + σ • A - B - P := z.cocycle i w r
  have hShift : f r = S - σ • I₁ := rfl
  have hRaw : (source ad).d v + t • S =
      σ • (I₀ + t • I₁) + σ • A - B - P + t • f r := by
    rw [hZ, hShift]
    simp only [smul_add, smul_sub]
    rw [smul_comm t σ I₁]
    abel
  calc
    _ = decode k T ((source ad).d v + t • S) := hD
    _ = decode k T (σ • (I₀ + t • I₁) + σ • A - B - P + t • f r) :=
      congrArg (decode k T) hRaw
    _ = σ • decode k T (I₀ + t • I₁) + σ • decode k T A -
          decode k T B - decode k T P + t • decode k T (f r) := by
      simp only [map_add, map_sub, map_smul]
    _ = _ := rfl

#print axioms originalPrismNativeHomogeneousWordSignedCoefficient31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
