import HigherReconstruction.MFMiddle
import HigherReconstruction.MCAssemble
import HigherReconstruction.DiagonalSelectedTwActual

/-! Do not re-choose an existential minimal-model witness at the
middle vertices. The two arrows after restriction along the inclusion
of the descended field are literally the two chosen arrows, including
the same raw cells and the same transferred mixed operation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
open FormalDiagonalHessian PointRecovery PointRecovery.Morita HHPrimitive
open HHPrimitive.Anchor BarTriangular BarVariation BarCoderivation HHBarMap
open ContactDescent.Small ContactDescent.Small.SelectedCells
open scoped Classical
set_option maxRecDepth 7000
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 185000
variable {k K : Type} [Field k] [Field K] {I I' : Type}
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁]
    [Algebra k R₀] [Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
    {S : Singularity k R₀} {S' : Singularity k R₁}
    {b : I → FormalDiagonalHessian.P k I} {b' : I' → FormalDiagonalHessian.P k I'}
    {r : Route S'.supported S.supported} {T : S.supported.Obj}
    (h : AtRegular (S:=S) (S':=S') r b b' T)
variable {J J' : ℤ → Type} [∀ n, Fintype (J n)] [∀ n, Fintype (J' n)]
  (A : SplitRecord b J) (B : SplitRecord b' J')

open HHPrimitive.Anchor.Local
open ContactDescent.Small.SelectedCells.FiniteTw

variable (pre : Subfield k) (cpre : Countable pre) (emb : Universal k K)

include cpre emb in
theorem with_answers (D : NativeMiddle.Family k)
    (m : Ops k (h.rows.some).labels.Label)
    (F : ShiftRows.Native.Projection (h.rows.some) m)
    (hm : ShiftRows.Native.Shape (h.rows.some) m) :
    ∃ d : h.Taken A B pre K,
      ∃ x : ShiftRows.Native.RawTw h.rows.some d.L h.rows.some.labels.originT 0 2,
      ∃ y : ShiftRows.Native.RawTw h.rows.some d.L h.rows.some.labels.originE 1 3,
      d.original = m ∧ d.cells = h.rawCells m F hm d.L x y ∧
      d.p.P.change d.p.base.subtype = h.explicitLeft A m D F hm ∧
      d.p.Q.change d.p.base.subtype =
        (h.explicitRight B m D F hm).insertCells (h.rawCells m F hm d.L x y) := by
  obtain ⟨N,L,c,align,⟨x⟩,⟨y⟩⟩ :=
    ShiftRows.Native.from_selected (h.rows.some) h.image.byE h.image.byT
  obtain ⟨init,pair,bin,whole,_⟩ := h.selected_explicit A B m D F hm L x y c
  obtain ⟨p⟩ := h.passage A B m L (h.rawCells m F hm L x y) _ _
    pre cpre emb init pair align bin whole
  let d : h.Taken A B pre K := ⟨N,L,m,h.rawCells m F hm L x y,_,_,init,p⟩
  exact ⟨d,x,y,rfl,rfl,p.p_old,p.q_old⟩


#print axioms with_answers
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
end

/-! Contact after the actual selected descent. No packaged Fibre,
SplitRecord or full-corner input is assumed. The named one-output
transfer inputs are at concrete contractions; COS, geometric, analytic
and rigidity hypotheses in the transported proof stay visible. -/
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


open HHPrimitive.Anchor (Live)
open HHPrimitive.Anchor.Local (chosenBasis)
open HHPrimitive.Anchor.Local.NativeMiddle (LHAt specified)
open DiagonalOrdinary
open ContactDescent.Small.SelectedCells.FiniteTw
open PointRecovery
open scoped Classical

/-- The one precise cleaned full Koszul complex. -/
def cleanHere : ∀ i, constantCoeff (D.normalized.cols i) = 0 :=
  minimal_split D.normalized.full_splits (nonlinear_origin D.normalized.chart.h)

def OperatorAt : Prop :=
  let A := KoszulChoice.canonical D.cleanHere
  KoszulChoice.LHSplit (SideData.KoszulC D.normalized.cols)
      (fun n => KoszulChoice.J I n → k) A.s A.p (fun n => -(A.t n)) →
    Nonempty (KoszulChoice.Operator A)

def selectedOperator (u : D.OperatorAt) : KoszulChoice.Operator (KoszulChoice.canonical D.cleanHere) :=
  (u (KoszulChoice.fibre_lh _)).some

def operatorRecord (u : D.OperatorAt) : SplitRecord D.normalized.cols (KoszulChoice.J I) :=
  KoszulChoice.Operator.record D.cleanHere (D.selectedOperator u) D.normalized.full_splits

theorem original_operator (u : D.OperatorAt) :
    Native.real (D.operatorRecord u).t = (D.selectedOperator u).F :=
  KoszulChoice.Operator.full_arrow D.cleanHere (D.selectedOperator u) D.normalized.full_splits

#print axioms cleanHere
#print axioms selectedOperator
#print axioms operatorRecord
#print axioms original_operator

variable {R R' : Type} [CommRing R] [CommRing R']
    [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
    {Z : Singularity k R} {Z' : Singularity k R'}

theorem concrete_to_contact
    (e : R ≃ₐ[k] Hyp D.potential) (e' : R' ≃ₐ[k] Hyp E.potential)
    (X : Singularity.Comparison D e Z) (X' : Singularity.Comparison E e' Z')
    (nz : D.potential ≠ 0) (nz' : E.potential ≠ 0)
    (p : OnPerfect Z'.supported Z.supported)
    (lh : ∀ Y : Live k, LHAt Y (chosenBasis Y))
    (u₀ : D.OperatorAt) (u₁ : E.OperatorAt)
    (mixed : ∀ {T : Z.supported.Obj}
      (a : Singularity.AtRegular (S:=Z) (S':=Z') (p.descend (X'.eligible nz') (X.eligible nz))
        D.normalized.cols E.normalized.cols T), ShiftRows.Native.ObjectLH a.rows.some)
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
  let A := D.operatorRecord u₀
  let B := E.operatorRecord u₁
  let mid := specified k lh
  obtain ⟨T,a⟩ := X.selected_normalized X' nz nz' p
  obtain ⟨mix⟩ := ShiftRows.Native.obtains a.rows.some (mixed a)
  obtain ⟨d,_⟩ := a.with_answers A B
    (ContactDescent.Small.field ∅) (ContactDescent.Small.count Set.countable_empty)
    emb mid _ mix.projection mix.shape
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

#print axioms concrete_to_contact
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end


