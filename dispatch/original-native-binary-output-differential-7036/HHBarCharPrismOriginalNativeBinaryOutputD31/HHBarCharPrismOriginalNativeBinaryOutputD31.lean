import HigherReconstruction.HHBarCharPrismOriginalNativeBinaryOutputSupport31
import HigherReconstruction.HHBarCharPrismOriginalSingletonNativeInputEncodeD31

/-! The original output differential d_t on the actual native binary
coefficient, also on each finite weighted sum of those coefficients.
The original source, target and z are unchanged. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism
open scoped BigOperators

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

theorem originalPrismNativeBinaryCoeff_outputD31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (r : ℕ) (i j l : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time j t) (time l t)).X q₁)
    (c : ((deform ad hx hw).reduced (time i t) (time j t)).X q₂) :
    let M := deform ad hx hw
    let C := M.reduced (time i t) (time l t)
    let m := p + q₁ + q₂ - 1
    let Z := originalPrismNativeBinaryCoeff31 M ad p q₁ q₂ z r i j l t a c
    let v := DiagonalBar.Prism.ev (z.co r) l [(MatrixBar.encode a, j), (MatrixBar.encode c, i)]
    (C.d m Z).val =
      decode k T ((source ad).d v + t • (twistOdd ad hx hw).shear l i v) := by
  intro M C m Z v
  have hv : MatrixBar.encode Z = v :=
    originalPrismNativeBinaryCoeff_encode31 M ad p q₁ q₂ z r i j l t a c
  have hD : MatrixBar.encode (C.d m Z) =
      (source ad).d (MatrixBar.encode Z) + t • (twistOdd ad hx hw).shear l i (MatrixBar.encode Z) :=
    originalPrismSingletonNativeInput_encodeD31 ad hx hw m i l t Z
  rw [hv] at hD
  exact (MatrixBar.read_encode (C.d m Z)).symm.trans (congrArg (decode k T) hD)

theorem originalPrismNativeBinaryWeighted_outputD31
    (ad : Adapted T b) {x : End k I} (hx : x ∈ Point.E (omitted0 k T) 3) (hw : wt 1 x)
    (p q₁ q₂ : ℤ) (z : DiagonalBar.Prism.Relative (twistOdd ad hx hw) p)
    (N : ℕ) (i j l : Bool) (t : k)
    (a : ((deform ad hx hw).reduced (time j t) (time l t)).X q₁)
    (c : ((deform ad hx hw).reduced (time i t) (time j t)).X q₂) :
    let M := deform ad hx hw
    let C := M.reduced (time i t) (time l t)
    let m := p + q₁ + q₂ - 1
    let v := fun r => DiagonalBar.Prism.ev (z.co r) l [(MatrixBar.encode a, j), (MatrixBar.encode c, i)]
    (C.d m (originalPrismNativeBinaryWeighted31 M ad p q₁ q₂ z N i j l t a c)).val =
      decode k T (∑ r ∈ Finset.range N, t ^ r •
        ((source ad).d (v r) + t • (twistOdd ad hx hw).shear l i (v r))) := by
  intro M C m v
  let Y : ℕ → C.X m := fun r => originalPrismNativeBinaryCoeff31 M ad p q₁ q₂ z r i j l t a c
  let Lin : C.X m →ₗ[k] ordinary k I := (space k T (m + 1)).subtype.comp (C.d m)
  let X (r : ℕ) : C.X m := t ^ r • Y r
  let H (r : ℕ) : MatrixBar.L k T :=
    (source ad).d (v r) + t • (twistOdd ad hx hw).shear l i (v r)
  change Lin (∑ r ∈ Finset.range N, X r) =
    decode k T (∑ r ∈ Finset.range N, t ^ r • H r)
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hR : Lin (Y r) = decode k T (H r) :=
    originalPrismNativeBinaryCoeff_outputD31 ad hx hw p q₁ q₂ z r i j l t a c
  calc
    _ = t ^ r • Lin (Y r) := Lin.map_smul (t ^ r) (Y r)
    _ = t ^ r • decode k T (H r) := congrArg (fun y : ordinary k I => t ^ r • y) hR
    _ = _ := ((decode k T).map_smul (t ^ r) (H r)).symm

#print axioms originalPrismNativeBinaryCoeff_outputD31
#print axioms originalPrismNativeBinaryWeighted_outputD31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
