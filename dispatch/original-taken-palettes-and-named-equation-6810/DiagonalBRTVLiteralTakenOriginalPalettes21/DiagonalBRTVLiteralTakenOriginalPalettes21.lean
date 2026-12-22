import HigherReconstruction.DiagonalBRTVLiteralTakenSiteAudit21

/-! Accept the comparison coefficients on the two original split palettes.
Expose the given-Taken telescope only at abstract split parameters. The
read to the restored labels is on the same axes, normalized order and
odd slot; no replacement unit, chart or Taken is selected here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge Moser.AffineZariski
open PointRecovery PointRecovery.Morita BRTV HHPrimitive HHPrimitive.Anchor
open ContactDescent.Small.SelectedCells HHBarMap BarTriangular BarVariation BarCoderivation Characteristic.Unfold
open ContactDescent.Small.SelectedCells.FiniteTw
open Characteristic.K.HExt.Unary.Monomial
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle
open Motion Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
open scoped Classical

universe z
variable {k h l : Type} [Field k] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l]
  {I I' J J' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  [Fintype J] [Fintype J'] {K : Type z} [Field K] [LinearOrder K]
  {R R' : Type} [CommRing R] [CommRing R']
  [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
  {Z : Singularity k R} {W : Singularity k R'}
  {J₀ J₁ : ℤ → Type} [∀ n, Fintype (J₀ n)] [∀ n, Fintype (J₁ n)]

theorem takenConclusion_of_original_palettes21
    (D : Split k I J) (E : Split k I' J')
    (charts : GeometricAt h)
    (units : Direct.Small.UnitAt h) (adj : COSat h)
    (np : D.potential ≠ 0) (nq : E.potential ≠ 0)
    (sq : D.o.isSome = true ∨ E.o.isSome = true → ∃ x : h, x*x = -1)
    (G : Hoch.Standard.{0,0} h)
    (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels D.residual) (D.normalized.ordered l))
    (P' : Palette h E.residual)
    (ex : Existence h D.residual) (al : Along h D.residual E.residual)
    (cmp : Uniqueness.{0,0} h) (cos : Graph.COS41.{0,0} h)
    (dr : D.o.isSome = true → DRComponentInput h D.residual)
    (dr' : DR22 (D.normalized.ordered h) (fixedLabels D.residual) (width D.residual))
    (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k)
    {P : Prop} (finish : D.SameProfile E → P) :
    takenConclusion21 (Z:=Z) (W:=W) D E h J₀ J₁ P := by
  unfold takenConclusion21
  intro r T a A B pre q
  have orderedProfile : D.SameProfile E :=
    sameProfile_on_restored_taken21 D E a A B q charts units adj np nq sq
      G μ scalar cf P' ex al cmp cos dr dr' ch nul
  exact finish orderedProfile

#print axioms takenConclusion_of_original_palettes21
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
