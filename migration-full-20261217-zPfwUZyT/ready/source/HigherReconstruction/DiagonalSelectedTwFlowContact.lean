import HigherReconstruction.DiagonalSelectedTwFlowPacket
import HigherReconstruction.DiagonalSelectedTwFlowSimple
/-!
# Contact from the actual unrenormalized mixed passage
No source or target singularity model over h, no extra copy of
the omitted-axis straightening, no compatibility of analytic data
with the ring isomorphism. Descend on the computed restricted series.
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


theorem through_packet
    (C M : Category.{0,0,1} h) (objects : ShiftRows.Slot.{0} → C.Obj)
    (Y : C.dg.Embedding M.dg) (hc : M.dg.Pretriangulated) (idc : Table.Karoubi.closed M.dg)
    (u : Composable.UnitData (FiniteTw.choose C objects) d.p.all_rows)
    (cosAdj : COSat h)
    (sq : D.o.isSome = true ∨ E.o.isSome = true → ∃ a : h, a*a = -1)
    (G : Hoch.Standard.{0,0} h)
    (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels (leftOver D E A B d).residual) ((leftOver D E A B d).normalized.ordered l))
    (P' : Palette h (rightOver D E A B d).residual)
    (ex : Existence h (leftOver D E A B d).residual) (al : Along h (leftOver D E A B d).residual (rightOver D E A B d).residual)
    (cmp : Uniqueness.{0,0} h) (cos : Graph.COS41.{0,0} h)
    (dr : (leftOver D E A B d).o.isSome = true → DRComponentInput h (leftOver D E A B d).residual)
    (dr' : DR22 ((leftOver D E A B d).normalized.ordered h) (fixedLabels (leftOver D E A B d).residual) (width (leftOver D E A B d).residual))
    (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k) :

    Fintype.card D.residual = Fintype.card E.residual ∧
      D.o.isSome = E.o.isSome ∧ Contact D.h E.h := by
  have r := primitive_packet D E A B d C M objects Y hc idc u cosAdj sq G
  have c := Transfer.Marked.from_primitive (A:=leftOver D E A B d) (B:=rightOver D E A B d)
    (v:=(d.p.U.change d.p.ι).b) (w:=(d.p.V.change d.p.ι).b) (T:=D.normalized.T)
    (U:=E.normalized.T) (marked_left D E A B d)
    (marked_right D E A B d) μ scalar cf P' ex al cmp cos dr dr' r
  have s := D.regularSplit.contact_of_full_descent E.regularSplit
    d.p.base.subtype d.p.ι d.p.U.f d.p.V.f (first_return D E A B d)
    (second_return D E A B d) r.1 ch nul c
  exact ⟨r.1,r.2.1,D.residual_contact.trans (s.trans E.residual_contact.symm)⟩

#print axioms through_packet
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
