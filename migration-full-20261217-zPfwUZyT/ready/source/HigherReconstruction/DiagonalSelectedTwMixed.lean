import HigherReconstruction.DiagonalSelectedTwTransit
import HigherReconstruction.DiagonalSelectedTwContact
import HigherReconstruction.LYNamed

/-! Both regular choices from the original equivalence on perfect
categories, and both unspecialized applications of the COS adjunction.
The normalized equation on the original side is used consistently,
including the omitted parameters; it is not definitionally the
unnormalized potential in general. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
open FormalDiagonalHessian PointRecovery PointRecovery.Morita HHPrimitive
open HHPrimitive.Anchor HHPrimitive.Anchor.Local
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open scoped Classical
set_option maxHeartbeats 2700000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 190000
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
  (pre : Subfield k) (cpre : Countable pre) (emb : Universal k K)

include cpre emb in
theorem through_actual (D : LHInput k)
    (l : ShiftRows.Native.ObjectLH h.rows.some) : Nonempty (h.Taken A B pre K) := by
  obtain ⟨a⟩ := ShiftRows.Native.obtains h.rows.some l
  exact h.selected_through A B pre cpre emb D _ a.projection a.shape

namespace Taken
variable {h A B pre} (d : h.Taken A B pre K)
    {C : Category.{0,0,1} K} {objects : ShiftRows.Slot.{0} → C.Obj}
    (u : Composable.UnitData (FiniteTw.choose C objects) d.p.all_rows)

theorem left_leg
    (E : COSLift.Envelope _ _ d.p.left_min) :
    Nonempty (FixedUniversalLeg (d.p.P.change d.p.ι) h.rows.some.labels.degree
      d.p.left_valid (d.p.U.change d.p.ι) d.p.u_valid C objects
      (u.family.r h.rows.some.labels.originE h.rows.some.labels.originE)) :=
  COSLift.chosen u.whole _ d.p.left_valid _ d.p.u_valid d.p.aligned A.u
    d.p.u_strict d.p.left_strict d.p.left_min E

theorem right_leg
    (E : COSLift.Envelope _ _ d.p.right_min) :
    Nonempty (FixedUniversalLeg (d.p.Q.change d.p.ι).diagonalAnchor h.rows.some.labels.degree
      ((d.p.Q.change d.p.ι).diagonalAnchor_valid d.L ShiftRows.orig h.rows.some.labels.degree
        d.p.right_valid) (d.p.V.change d.p.ι) d.p.v_valid C objects
      (u.family.r h.rows.some.labels.originT h.rows.some.labels.originT)) :=
  COSLift.chosen u.whole (d.p.Q.change d.p.ι).diagonalAnchor
    ((d.p.Q.change d.p.ι).diagonalAnchor_valid d.L ShiftRows.orig h.rows.some.labels.degree
      d.p.right_valid) _ d.p.v_valid rfl B.u
    d.p.v_strict d.p.right_strict d.p.right_min E

#print axioms left_leg
#print axioms right_leg
end Taken

#print axioms through_actual
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
end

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



open HHPrimitive.Anchor.Local (LHInput)
open Singularity
open ContactDescent.Small.SelectedCells.FiniteTw
/-- At the original supported pair, the charts in the Orlov arrows
are those of the normalized splits. Keep exactly those columns. -/
def regularSplit : Split k I J :=
  ⟨D.y,D.w,D.o,D.coord,D.normalized.h,D.normalized.order⟩

variable {F₀ F₁ : ℤ → Type} [∀ n, Fintype (F₀ n)] [∀ n, Fintype (F₁ n)]
    (A : SplitRecord D.normalized.cols F₀) (B : SplitRecord E.normalized.cols F₁)
    {R R' : Type} [CommRing R] [CommRing R']
    [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
    {Z : Singularity k R} {Z' : Singularity k R'}

omit [CharZero h] in
theorem selected_on_perfect
    {e : R ≃ₐ[k] Hyp D.potential} {e' : R' ≃ₐ[k] Hyp E.potential}
    (X : Singularity.Comparison D e Z) (X' : Singularity.Comparison E e' Z')
    (nz : D.potential ≠ 0) (nz' : E.potential ≠ 0)
    (p : OnPerfect Z'.supported Z.supported)
    (pre : Subfield k) (cpre : Countable pre) (emb : Universal k h)
    (lh : LHInput k)
    (obj : ∀ {T : Z.supported.Obj}
      (a : AtRegular (S:=Z) (S':=Z') (p.descend (X'.eligible nz') (X.eligible nz))
        D.normalized.cols E.normalized.cols T), ShiftRows.Native.ObjectLH a.rows.some) :
    ∃ T, ∃ a : AtRegular (S:=Z) (S':=Z') (p.descend (X'.eligible nz') (X.eligible nz))
      D.normalized.cols E.normalized.cols T, Nonempty (a.Taken A B pre h) := by
  obtain ⟨T,a⟩ := X.selected_normalized X' nz nz' p
  exact ⟨T,a,a.through_actual A B pre cpre emb lh (obj a)⟩

variable {r : Route Z'.supported Z.supported} {T₀ : Z.supported.Obj}
    {a : AtRegular (S:=Z) (S':=Z') r D.normalized.cols E.normalized.cols T₀}
    {pre : Subfield k} (d : a.Taken A B pre h)

omit [CharZero h] in
theorem first_return :
    MvPowerSeries.map d.p.base.subtype d.p.U.f = D.regularSplit.potential :=
  (show MvPowerSeries.map d.p.base.subtype d.p.U.f = A.f from
    congrArg SideData.f d.p.u_old).trans (A.split.symm.trans D.normalized.full_splits)

omit [CharZero h] in
theorem second_return :
    MvPowerSeries.map d.p.base.subtype d.p.V.f = E.regularSplit.potential :=
  (show MvPowerSeries.map d.p.base.subtype d.p.V.f = B.f from
    congrArg SideData.f d.p.v_old).trans (B.split.symm.trans E.normalized.full_splits)

/-- Recovered full potentials, now interpreted in the same target field.
No closure or embedding of the whole original field is used. -/
abbrev leftOver : Split h I J :=
  (D.regularSplit.restored d.p.base.subtype d.p.U.f
    (first_return D E A B d)).change d.p.ι

abbrev rightOver : Split h I' J' :=
  (E.regularSplit.restored d.p.base.subtype d.p.V.f
    (second_return D E A B d)).change d.p.ι

omit [CharZero h] in
theorem first_recovered :
    (leftOver D E A B d).potential = (d.p.U.change d.p.ι).f := by
  unfold leftOver
  rw [changed_potential,restored_potential]; rfl

omit [CharZero h] in
theorem second_recovered :
    (rightOver D E A B d).potential = (d.p.V.change d.p.ι).f := by
  unfold rightOver
  rw [changed_potential,restored_potential]; rfl

#print axioms selected_on_perfect
#print axioms first_return
#print axioms second_return
#print axioms first_recovered
#print axioms second_recovered


variable {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁]
  [_root_.Algebra h R₀] [_root_.Algebra h R₁] [IsLocalRing R₀] [IsLocalRing R₁]

/-- Named Orlov + PV input on ordinary fibres, not a comparison of two
different supported categories. A fixed target receives this input
at the transported equation *and* at the normalizer's chart. -/
def BRTVon (S : Singularity h R₀) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (q : P h I), q ≠ 0 →
    q ∈ IsLocalRing.maximalIdeal (P h I)^2 →
    ∀ (e : R₀ ≃ₐ[h] Hyp q), Nonempty (FullSource (Fibre.ofEquiv e) S)

theorem both_charts (W : Split h I J) (S : Singularity h R₀) (u : BRTVon S)
    (e : R₀ ≃ₐ[h] Hyp W.potential) (nz : W.potential ≠ 0)
    (q : P h I) (eq : W.potential = q) :
    Nonempty (Singularity.Comparison W e S) ∧ ∃ f : Fibre h R₀ q, Nonempty (FullSource f S) := by
  have w : FullSource (Source.presentation W e) S :=
    (u _ (W.preserves_nonzero nz) W.normalized.chart.h (Source.adjusted W e)).some
  refine ⟨⟨w.orlov,w.coker,w.pv⟩,?_⟩
  subst q
  exact ⟨Fibre.ofEquiv e,u _ nz (full_order W) e⟩

omit [CharZero k] [CharZero h] in
theorem nz_after (F : k₀ →+* k) (i : k₀ →+* h)
    (q : P k₀ I) (e : MvPowerSeries.map F q = D.potential) (nz : D.potential ≠ 0) :
    ((D.restored F q e).change i).potential ≠ 0 := by
  rw [changed_potential,restored_potential]
  intro x
  apply nz
  rw [← e,show q = 0 from series_injective i (x.trans (map_zero _).symm),map_zero]

#print axioms both_charts
#print axioms nz_after

def KellerAt (S : Singularity h R₀) (M : Category.{0,0,1} h) : Prop :=
  (S.supported.dg.Pretriangulated ∧ Table.Karoubi.closed S.supported.dg) →
  M.dg.Pretriangulated → Table.Karoubi.closed M.dg →
  ∀ (x : M.Obj) (p : COS.Zigzag (Assemble.dg (S.supported.dg.atLabel S.marked))
    (Assemble.dg (M.dg.atLabel x))),
    Assemble.Marks M.dg x p → Nonempty (PointedRoof S M x)

/-- The only one-object universal property used for the two legs.
It is an input for arbitrary strict minimal sources and arbitrary
dg targets, not a supplied solution of this comparison square. -/
def COSat (h : Type) [Field h] : Prop :=
  ∀ {J : ℤ → Type} [∀ n, Fintype (J n)] (u : Sigma J) (m : Ops h (Sigma J))
    (s : StrictMinimal (susp J) u m), Nonempty (COSLift.Envelope u m s)

/-- A marked dg comparison at the transported coefficients. The
two distinct selected objects are never identified. The one mixed
unit, and the two uses of the one-object adjunction, are the COS
inputs. No marks, Tw objects, diagonals, end arrows or commutative
squares remain to be supplied here. -/
theorem through_mixed
    (S : Singularity h R₀) (T : Singularity h R₁)
    (e₀ : R₀ ≃ₐ[h] Hyp (leftOver D E A B d).potential)
    (e₁ : R₁ ≃ₐ[h] Hyp (rightOver D E A B d).potential)
    (bs : BRTVon S) (bt : BRTVon T)
    (C M : Category.{0,0,1} h) (objects : ShiftRows.Slot.{0} → C.Obj)
    (Y : C.dg.Embedding M.dg) (hc : M.dg.Pretriangulated) (idc : Table.Karoubi.closed M.dg)
    (u : Composable.UnitData (FiniteTw.choose C objects) d.p.all_rows)
    (cosAdj : COSat h) (ks : KellerAt S M) (kt : KellerAt T M)
    (nz₀ : D.potential ≠ 0) (nz₁ : E.potential ≠ 0)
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
  have z₀ : (leftOver D E A B d).potential ≠ 0 :=
    D.regularSplit.nz_after _ _ _ (first_return D E A B d) (D.preserves_nonzero nz₀)
  have z₁ : (rightOver D E A B d).potential ≠ 0 :=
    E.regularSplit.nz_after _ _ _ (second_return D E A B d) (E.preserves_nonzero nz₁)
  obtain ⟨⟨U⟩,ff,⟨leftSource⟩⟩ := both_charts _ S bs e₀ z₀ _ (first_recovered D E A B d)
  obtain ⟨⟨V⟩,ft,⟨rightSource⟩⟩ := both_charts _ T bt e₁ z₁ _ (second_recovered D E A B d)
  obtain ⟨left⟩ := d.left_leg u (cosAdj _ _ d.p.left_min).some
  obtain ⟨right⟩ := d.right_leg u (cosAdj _ _ d.p.right_min).some
  obtain ⟨rank,par,c⟩ := D.regularSplit.same_twist_contact E.regularSplit
    d.p.base.subtype d.p.ι d.p.U.f d.p.V.f (first_return D E A B d) (second_return D E A B d)
    S T e₀ e₁ U V C M objects Y hc (d.p.Q.change d.p.ι) (d.p.P.change d.p.ι)
    d.L ShiftRows.orig a.rows.some.labels.degree d.p.right_valid d.p.left_valid
    (d.p.U.change d.p.ι) (d.p.V.change d.p.ι) rfl rfl d.p.u_valid d.p.v_valid
    d.p.aligned a.rows.some.unitLabel d.p.all_rows u.family left right
    ff leftSource ft rightSource
    (fun p hp => (ks (U.eligible z₀) hc idc _ p hp).some)
    (fun p hp => (kt (V.eligible z₁) hc idc _ p hp).some)
    _ u.whole d.p.slots d.p.markedT d.p.markedE
    (D.preserves_nonzero nz₀) (E.preserves_nonzero nz₁) sq G μ scalar cf P' ex al cmp cos dr dr' ch nul
  exact ⟨rank,par,D.residual_contact.trans (c.trans E.residual_contact.symm)⟩

#print axioms through_mixed
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end

