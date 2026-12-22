import HigherReconstruction.DiagonalSelectedTwZigzagPalette
import HigherReconstruction.DiagonalSelectedTwFlowPacket
import HigherReconstruction.DiagonalSelectedTwFlowHulls
/-!
# Export the angular interval on the actual two split equations
No component argument, graph equality, normalization of the unary
term or change between Laurent coordinates is assumed. Keep the
measured width; in odd parity center the actual gauge before restriction.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.Marked
open PointRecovery PointRecovery.Morita HHPrimitive HHBarMap
open FormalDiagonalHessian Axis.MatrixBar.FirstJet Axis.Residual Axis.Residual.Small
open Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
universe z
variable {K : Type z} [Field K] [LinearOrder K] {l : Type} [Field l] [CharZero l]
variable {h I J I' J' : Type} [Field h] [CharZero h]
  [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype I'] [DecidableEq I'] [Fintype J']
  {A : Split h I J} {v : I → P h I} {T : Finset I}
  {B : Split h I' J'} {w : I' → P h I'} {U : Finset I'}
  (a : Marked A v T) (b : Marked B w U)
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 9200


open Stage.Shift.DR

include a b in
theorem contact_at_packet (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels A.residual) (A.normalized.ordered l))
    (P' : Palette h B.residual)
    (along : Crossing.{0,0} h) (cmp : Uniqueness.{0,0} h) (cos : Graph.COS41.{0,0} h)
    (dr : FixedRoof.AngularOnly (μ.changeScalar scalar) (fixedLabels A.residual)
      (A.normalized.ordered h) (hw A.residual))
    (r : HExt.Match v A.y A.w A.o w B.y B.w B.o) :
    Contact A.h B.h := by
  obtain ⟨rank,parity,z⟩ := r
  let x := Layout.simple v A.y A.w A.o
  let y := Layout.simple w B.y B.w B.o
  have sp : DiagonalMixed.Splits A.h x := simple_split a.split
  have sq : DiagonalMixed.Splits B.h y := simple_split b.split
  have d : HExt.Deep x := deep_simple A.y a.shape
  have e : HExt.Deep y := deep_simple B.y b.shape
  change Zigzag (HExt.model x A.o.isSome) (HExt.model y B.o.isSome) at z
  rw [← parity] at z
  let P := A.normalized.ordered h
  let V := μ.changeScalar scalar
  have law : A5 V (fixedLabels A.residual) P :=
    Unsuspend.Scalar.measured_A5_change (fixedLabels A.residual) scalar μ cf
  exact via_palette_zigzag P' (hw A.residual) law along cmp cos dr
    (large A.residual) rank sp sq d e z

#print axioms contact_at_packet
end HigherReconstruction.Characteristic.K.HExt.Polar.Transfer.Marked
end

/-!
# The fixed simplicial calls on the actual packet
The equations transferred from the common coefficient field are
used both in the primitive comparison and the last descent step.
-/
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
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8500



open Singularity
open ContactDescent.Small.SelectedCells.FiniteTw
variable {F₀ F₁ : ℤ → Type} [∀ n, Fintype (F₀ n)] [∀ n, Fintype (F₁ n)]
    (A : SplitRecord D.normalized.cols F₀) (B : SplitRecord E.normalized.cols F₁)
    {R R' : Type} [CommRing R] [CommRing R']
    [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
    {Z : Singularity k R} {Z' : Singularity k R'}

variable {r : Route Z'.supported Z.supported} {T₀ : Z.supported.Obj}
    {a : AtRegular (S:=Z) (S':=Z') r D.normalized.cols E.normalized.cols T₀}
    {pre : Subfield k} (d : a.Taken A B pre h)


theorem via_packet
    (C M : Category.{0,0,1} h) (objects : ShiftRows.Slot.{0} → C.Obj)
    (Y : C.dg.Embedding M.dg) (hc : M.dg.Pretriangulated) (idc : Table.Karoubi.closed M.dg)
    (u : Composable.UnitData (FiniteTw.choose C objects) d.p.all_rows)
    (cosAdj : COSat h)
    (sq : D.o.isSome = true ∨ E.o.isSome = true → ∃ a : h, a*a = -1)
    (G : Hoch.Standard.{0,0} h)
    (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels (leftOver D E A B d).residual) ((leftOver D E A B d).normalized.ordered l))
    (P' : Palette h (rightOver D E A B d).residual)
    (along : Crossing.{0,0} h) (cmp : Uniqueness.{0,0} h) (cos : Graph.COS41.{0,0} h)
    (dr : Stage.Shift.DR.FixedRoof.AngularOnly (μ.changeScalar scalar)
      (fixedLabels D.residual) (D.normalized.ordered h) (hw D.residual))
    (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k) :

    Fintype.card D.residual = Fintype.card E.residual ∧
      D.o.isSome = E.o.isSome ∧ Contact D.h E.h := by
  have r := primitive_packet D E A B d C M objects Y hc idc u cosAdj sq G
  have c := Transfer.Marked.contact_at_packet (A:=leftOver D E A B d) (B:=rightOver D E A B d)
    (v:=(d.p.U.change d.p.ι).b) (w:=(d.p.V.change d.p.ι).b) (T:=D.normalized.T)
    (U:=E.normalized.T) (marked_left D E A B d)
    (marked_right D E A B d) μ scalar cf P' along cmp cos dr r
  have s := D.regularSplit.contact_of_full_descent E.regularSplit
    d.p.base.subtype d.p.ι d.p.U.f d.p.V.f (first_return D E A B d)
    (second_return D E A B d) r.1 ch nul c
  exact ⟨r.1,r.2.1,D.residual_contact.trans (s.trans E.residual_contact.symm)⟩

#print axioms via_packet
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
