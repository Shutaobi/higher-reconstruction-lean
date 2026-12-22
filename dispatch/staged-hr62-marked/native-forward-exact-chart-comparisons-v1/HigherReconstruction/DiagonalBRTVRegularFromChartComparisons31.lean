import HigherReconstruction.DiagonalSelectedTwActual

/-! Forward reconstruction from the precise chart comparisons
consumed by the frozen proof. The original OnPerfect and all
transported-chart, analytic and categorical inputs remain identical.
The discarded second FullSource of each initial both_charts
application does not occur in the selected route. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge Moser.AffineZariski
open PointRecovery.Morita BRTV
open HHPrimitive
open ContactDescent.Small.SelectedCells HHBarMap BarTriangular BarVariation BarCoderivation Characteristic.Unfold
open Characteristic.K.HExt.Unary.Monomial
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle
open Motion Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
universe z
variable {k k₀ h l : Type} [Field k] [Field k₀] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l]
  {I I' J J' : Type} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype I'] [DecidableEq I'] [Fintype J']
  (D : Split k I J) (E : Split k I' J')
variable {K : Type z} [Field K] [LinearOrder K]
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8500


open HHPrimitive.Anchor.Local (LHInput)
open ContactDescent.Small.SelectedCells.FiniteTw
open PointRecovery
open scoped Classical

variable {R R' : Type} [CommRing R] [CommRing R']
    [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
    {Z : Singularity k R} {Z' : Singularity k R'}

theorem regular_to_contact_from_comparisons31
    {e : R ≃ₐ[k] Hyp D.potential} {e' : R' ≃ₐ[k] Hyp E.potential}
    (X : Singularity.Comparison D e Z) (X' : Singularity.Comparison E e' Z')
    (nz : D.potential ≠ 0) (nz' : E.potential ≠ 0)
    (p : OnPerfect Z'.supported Z.supported)
    (lh : LHInput k) (up : TransferAt k) (mixed : ShiftTransferAt k)
    (emb : Universal k h) (charts : GeometricAt h)
    (unit : COSmany h) (adj : COSat h) (perf : PerfectAt h) (modules : FreeModels h)
    (sq : D.o.isSome = true ∨ E.o.isSome = true → ∃ a : h, a*a = -1)
    (G : Hoch.Standard.{0,0} h)
    (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels D.residual) (D.normalized.ordered l))
    (ex : Kadeishvili.{0,0} h) (al : Crossing.{0,0} h)
    (cmp : Uniqueness.{0,0} h) (cos : Graph.COS41.{0,0} h)
    (dr : D.o.isSome = true → DRComponentInput h D.residual)
    (dr' : DR22 (D.normalized.ordered h) (fixedLabels D.residual) (width D.residual))
    (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k) :
    Fintype.card D.residual = Fintype.card E.residual ∧
      D.o.isSome = E.o.isSome ∧ Contact D.h E.h := by
  let A := D.probe up
  let B := E.probe up
  obtain ⟨T,a,⟨d⟩⟩ := selected_on_perfect D E A B X X' nz nz' p
    (ContactDescent.Small.field ∅) (ContactDescent.Small.count Set.countable_empty)
    emb lh (fun a => mixed a.rows.some)
  let V := leftOver D E A B d
  let W := rightOver D E A B d
  have nv : V.potential ≠ 0 :=
    D.regularSplit.nz_after d.p.base.subtype d.p.ι d.p.U.f
      (first_return D E A B d) (D.preserves_nonzero nz)
  have nw : W.potential ≠ 0 :=
    E.regularSplit.nz_after d.p.base.subtype d.p.ι d.p.V.f
      (second_return D E A B d) (E.preserves_nonzero nz')
  letI : IsLocalRing (Hyp V.potential) := quotient_local _ (full_order V)
  letI : IsLocalRing (Hyp W.potential) := quotient_local _ (full_order W)
  obtain ⟨S,bs⟩ := charts _ nv (full_order V)
  obtain ⟨S',bt⟩ := charts _ nw (full_order W)
  obtain ⟨C,objects,⟨u⟩⟩ := unit d.p.all_rows
  obtain ⟨M,⟨Y⟩,hc,idc⟩ := perf C
  exact through_mixed D E A B d S S' AlgEquiv.refl AlgEquiv.refl bs bt
    C M objects Y hc idc u adj (modules.each S M) (modules.each S' M)
    nz nz' sq G μ scalar cf (E.normalized.ordered h)
    ex.existence al.transport cmp cos dr dr' ch nul

#print axioms regular_to_contact_from_comparisons31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
