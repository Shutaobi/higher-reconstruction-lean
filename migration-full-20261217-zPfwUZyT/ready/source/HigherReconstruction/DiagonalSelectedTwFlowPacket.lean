import HigherReconstruction.DiagonalSelectedTwFlowHulls
/-!
# Decompose the actual mixed passage without any geometric input over h
The same full columns from the original selected packet are used on
both endomorphism paths and in the two scalar-transferred charts. The
common table side is marked by the two *different* chosen objects.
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
section Legs
variable {O A : Type} {H : Incidence A O} {e t : O} {N : ℕ}
  {F₀ F₁ : ℤ → Type} [∀ n, Fintype (F₀ n)] [∀ n, Fintype (F₁ n)]

variable {X : Split h I J} {X' : Split h I' J'} {U : Finset I} {U' : Finset I'}
theorem from_legs
    (C M : Category.{0,0,1} h) (objects : O → C.Obj)
    (Y : C.dg.Embedding M.dg) (hc : M.dg.Pretriangulated) (idc : Table.Karoubi.closed M.dg)
    (R : ChosenGenerator h A (Sigma F₁) N H t)
    (P₀ : AnchoredArrow h A (Sigma F₀) H e)
    (L : ContactDescent.Small.SelectedCells.Layout O N) (forgetShift : O → O) (g : A → ℤ)
    (vr : R.Valid L forgetShift e g (susp F₁)) (vp : P₀.Valid g (susp F₀))
    (S₀ : SideData h I false F₀) (S₁ : SideData h I' false F₁)
    (vl : S₀.FullValid P₀.source) (vv : S₁.FullValid R.source)
    (same : P₀.base = R.base) (unit : O → A) (whole : Objectwise H g unit R.base)
    (family : UniversalFamily g unit R.base whole C objects)
    (left : FixedUniversalLeg P₀ g vp S₀ vl C objects (family.r e e))
    (right : FixedUniversalLeg R.diagonalAnchor g
      (R.diagonalAnchor_valid L forgetShift g vr) S₁ vv C objects (family.r t t))
    (grid : FiniteTw.Grid C objects)
    (push : FiniteTw.Whole grid family)
    (marks : FiniteTw.Whole.SlotMarks L forgetShift H g unit R.base)
    (tm : ActiveRows.Mark L unit t 0 R.cells.t)
    (em : ActiveRows.Mark L unit e 1 R.cells.e)
    (ha : Transfer.Marked X S₀.b U) (hb : Transfer.Marked X' S₁.b U')
    (sq : X.o.isSome = true ∨ X'.o.isSome = true → ∃ z : h, z*z = -1)
    (G : Hoch.Standard.{0,0} h) :
    HExt.Match S₀.b X.y X.w X.o S₁.b X'.y X'.w X'.o := by
  let ar := R.diagonalAnchor
  let av := R.diagonalAnchor_valid L forgetShift g vr
  let lu := FixedUniversalLeg.atUniversal P₀ g vp S₀ vl C objects _ left (family.quasi e e)
  let ru := FixedUniversalLeg.atUniversal ar g av S₁ vv C objects _ right (family.quasi t t)
  let lEdge := AtUniversalUnit.toRectified P₀ g vp S₀ vl C M objects lu Y
  let rEdge := AtUniversalUnit.toRectified ar g av S₁ vv C M objects ru Y
  have o : Objectwise H g unit P₀.base := same.symm ▸ whole
  have cL : Minimal (g ∘ (Subtype.val : HomLabel H e e → A)) P₀.target :=
    (o.two_corners e e).1
  have cR : Minimal (g ∘ (Subtype.val : HomLabel H t t → A)) ar.target :=
    (whole.two_corners t t).1
  let pl : COS.Zigzag (Assemble.dg (HExt.model S₀.b false)) (Assemble.dg (M.dg.atLabel (Y.obj (objects e)))) :=
    RectifiedOne.path P₀ g vp S₀ vl M (Y.obj (objects e)) lEdge cL
  let pr : COS.Zigzag (Assemble.dg (HExt.model S₁.b false)) (Assemble.dg (M.dg.atLabel (Y.obj (objects t)))) :=
    RectifiedOne.path ar g av S₁ vv M (Y.obj (objects t)) rEdge cR
  obtain ⟨byE,byT⟩ := push.actual_hulls Y L forgetShift e t R.cells hc vr.chosen
    vr.incidence vr.thick marks tm em
  exact Transfer.Marked.from_paths ha hb (M:=M) (e:=Y.obj (objects e)) (t:=Y.obj (objects t))
    hc idc pl pr byE byT sq G
#print axioms from_legs
end Legs

variable {F₀ F₁ : ℤ → Type} [∀ n, Fintype (F₀ n)] [∀ n, Fintype (F₁ n)]
    (A : SplitRecord D.normalized.cols F₀) (B : SplitRecord E.normalized.cols F₁)
    {R R' : Type} [CommRing R] [CommRing R']
    [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
    {Z : Singularity k R} {Z' : Singularity k R'}

variable {r : Route Z'.supported Z.supported} {T₀ : Z.supported.Obj}
    {a : AtRegular (S:=Z) (S':=Z') r D.normalized.cols E.normalized.cols T₀}
    {pre : Subfield k} (d : a.Taken A B pre h)


theorem marked_left : Transfer.Marked (leftOver D E A B d)
    (d.p.U.change d.p.ι).b D.normalized.T :=
  Transfer.transferred d.p.base.subtype d.p.ι D d.p.U.f d.p.U.b
    (first_return D E A B d) (congrArg SideData.b d.p.u_old)

theorem marked_right : Transfer.Marked (rightOver D E A B d)
    (d.p.V.change d.p.ι).b E.normalized.T :=
  Transfer.transferred d.p.base.subtype d.p.ι E d.p.V.f d.p.V.b
    (second_return D E A B d) (congrArg SideData.b d.p.v_old)

theorem primitive_packet
    (C M : Category.{0,0,1} h) (objects : ShiftRows.Slot.{0} → C.Obj)
    (Y : C.dg.Embedding M.dg) (hc : M.dg.Pretriangulated) (idc : Table.Karoubi.closed M.dg)
    (u : Composable.UnitData (FiniteTw.choose C objects) d.p.all_rows)
    (cosAdj : COSat h)
    (sq : D.o.isSome = true ∨ E.o.isSome = true → ∃ x : h, x*x = -1)
    (G : Hoch.Standard.{0,0} h) :
    HExt.Match (d.p.U.change d.p.ι).b D.y D.w D.o
      (d.p.V.change d.p.ι).b E.y E.w E.o := by
  let left := (d.left_leg u (cosAdj _ _ d.p.left_min).some).some
  let right := (d.right_leg u (cosAdj _ _ d.p.right_min).some).some
  exact from_legs (O:=ShiftRows.Slot.{0}) (A:=a.rows.some.labels.Label)
    (H:=a.rows.some.matrixIncidence) (e:=a.rows.some.labels.originE) (t:=a.rows.some.labels.originT)
    (N:=d.N) (F₀:=F₀) (F₁:=F₁) (X:=leftOver D E A B d) (X':=rightOver D E A B d)
    (U:=D.normalized.T) (U':=E.normalized.T)
    C M objects Y hc idc (d.p.Q.change d.p.ι) (d.p.P.change d.p.ι)
    d.L ShiftRows.orig a.rows.some.labels.degree d.p.right_valid d.p.left_valid
    (d.p.U.change d.p.ι) (d.p.V.change d.p.ι) d.p.u_valid d.p.v_valid
    d.p.aligned a.rows.some.unitLabel d.p.all_rows u.family left right
    (FiniteTw.choose C objects) u.whole d.p.slots d.p.markedT d.p.markedE
    (marked_left D E A B d) (marked_right D E A B d) sq G

#print axioms marked_left
#print axioms marked_right
#print axioms primitive_packet
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
