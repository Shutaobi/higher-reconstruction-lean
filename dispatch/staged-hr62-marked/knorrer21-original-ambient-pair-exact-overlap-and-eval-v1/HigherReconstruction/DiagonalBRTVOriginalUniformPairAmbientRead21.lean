import HigherReconstruction.HRMarkedOriginalKellerAuxiliaryInverse31
import HigherReconstruction.DiagonalPaintAtlas

/-! Use the same Uniform and the same ambient Hochschild class in the
actual attached two-colour graph. The original full restriction at
colour zero agrees with the chosen auxiliary comparison, and the same
mixed cocycle evaluates at both named objects. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Hoch
open DiagonalBar.Crossing.Two (Cocycle)

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

theorem originalUniformPair_ambientRead21 (C : Chart T b) (U₀ : Hoch.Uniform.{u,v} k)
    (W : Potential k T) (x : (U₀.panels.large.atCat C.geometry).groups.X (-1)) :
    ∃ z : Cocycle (twistOdd C.ad W.order W.weight) (-1),
      C.auxiliary.run (-1) ((source C.ad).bar.cls (-1) (z.atObj false)) =
        (C.rawOf U₀).keller.point.run.run (-1) x ∧
      ∀ i : Bool,
        ((U₀.panels.large.atCat C.geometry).reading.act x).val
          ((C.supportedPair C.supported W).obj i) =
        (C.supportedPair C.supported W).mapH i i (C.evaluateTwo W z i) := by
  let D := C.rawOf U₀
  let A := D.keller
  let x₀ : A.ambient.groups.X (-1) := x
  let y : (fullValues b).X (-1) := A.point.run.run (-1) x₀
  obtain ⟨z, hz, hread⟩ := (A.pair W).choose x₀
  refine ⟨z, ?_, hread⟩
  have hc : (A.pair W).atZero.run (-1) x₀ = A.small.pull.run (-1) y :=
    A.compose W ⟨C.agreement W⟩ (C.color_full W) C.whole_full x₀
  have hcl : (source C.ad).bar.cls (-1) (z.atObj false) = A.small.pull.run (-1) y :=
    hz.trans hc
  have hi : A.small.pull.run (-1) y = (C.auxiliary.inv C.auxiliary_bij).run (-1) y :=
    audit_rawKeller_small_is_auxiliary_inv31 D y
  calc
    C.auxiliary.run (-1) ((source C.ad).bar.cls (-1) (z.atObj false)) =
        C.auxiliary.run (-1) (A.small.pull.run (-1) y) :=
      congrArg (fun a : C.smallValues.X (-1) => C.auxiliary.run (-1) a) hcl
    _ = C.auxiliary.run (-1) ((C.auxiliary.inv C.auxiliary_bij).run (-1) y) :=
      congrArg (fun a : C.smallValues.X (-1) => C.auxiliary.run (-1) a) hi
    _ = y := C.auxiliary.after_inv C.auxiliary_bij y

#print axioms originalUniformPair_ambientRead21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
