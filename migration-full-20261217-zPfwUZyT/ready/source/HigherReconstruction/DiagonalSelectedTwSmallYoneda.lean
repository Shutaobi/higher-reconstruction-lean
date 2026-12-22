import HigherReconstruction.DiagonalSelectedTwAllDirections

/-! Restrict the mixed category to the slots actually used in §3.2.
Labels can repeat as objects in the ambient category. We retain the
literal chain maps, suspension signs and Taylor coefficients. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Confine
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open PointRecovery.Morita DiagonalTower DiagonalEnriched
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 7500
variable {k A O : Type} [Field k] {M C : Category.{0,0,1} k} {objects : O → C.Obj}
    {H : Incidence A O} {g : A → ℤ} {t : O → A} {m : Ops k A} {W : Objectwise H g t m}

def raiseCat (L : Table.{0,0,0} k O) : Category.{0,0,1} k :=
  ⟨ULift.{1} O,L.full ULift.down⟩

def mark (L : Table.{0,0,0} k O) : O → (raiseCat L).Obj := ULift.up

def push {L : Table.{0,0,0} k O} (Y : L.Embedding M.dg) : (raiseCat L).dg.Embedding M.dg :=
  ⟨Y.obj ∘ ULift.down,Y.arrow.restrict ULift.down⟩

theorem on_mark {L : Table.{0,0,0} k O} (Y : L.Embedding M.dg) (i j : O) :
    ((push Y).arrow.f (mark L i) (mark L j)) = Y.arrow.f i j := rfl

abbrev grid (L : Table.{0,0,0} k O) := FiniteTw.choose (raiseCat L) (mark L)

/-- No new basis, multiplication, unary sign or incidence convention. -/
theorem raw (C : Category.{0,0,1} k) (objects : O → C.Obj) :
    (grid (C.dg.full objects)).raw = (FiniteTw.choose C objects).raw := by
  funext w
  match w with
  | [] => rfl
  | [⟨(_,_,_),_⟩] => rfl
  | [⟨(_,_,_),_⟩,⟨(_,_,_),_⟩] => rfl
  | _::_::_::_ => rfl

variable (u : Composable.UnitData (FiniteTw.choose C objects) W)

/-- Carry every mixed row, including the same cohomology unit at
each repeated label and all higher strictly unital rows. -/
def data : Composable.UnitData (grid (C.dg.full objects)) W :=
  ⟨u.f,u.identity,u.higher,by rw [raw]; exact u.rows,u.quasi⟩

theorem same_first (i j : O) :
    (data u).family.r i j = u.family.r i j := rfl

theorem same_whole : (data u).whole.F = u.whole.F := rfl

theorem same_entries {N : ℕ} (Y : (C.dg.full objects).Embedding M.dg)
    (D : Layout O N) (a : Fin 4) (δ : Mat k A N) (i j : Fin N) :
    (data u).whole.yoneda (push Y) D a δ i j =
      (Y.arrow.f (D.atSlot a j) (D.atSlot a i)).app 1
        ((FiniteTw.choose C objects).vector D a (image u.whole.F δ) i j) := rfl

#print axioms push
#print axioms on_mark
#print axioms raw
#print axioms data
#print axioms same_first
#print axioms same_whole
#print axioms same_entries
end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw.Confine

namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small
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
open ResidueDual.Node.Chart (Equation Morse fixedLabels sqrt_neg)
open ResidueDual.Node.Chart.OneWidth
open HHPrimitive.Anchor (Live)
open HHPrimitive.Anchor.Local (chosenBasis)
open HHPrimitive.Anchor.Local.NativeMiddle (LHAt)
open PointRecovery
open scoped Classical
open PrimeGrowth.Hypersurface
universe z
variable {k h l : Type} [Field k] [Field h] [Field l]
  [CharZero k] [CharZero h] [CharZero l] [Uncountable h]
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type z} [Field K] [LinearOrder K]
  {R S : Type} [CommRing R] [CommRing S]
  [_root_.Algebra k R] [_root_.Algebra k S] [IsLocalRing R] [IsLocalRing S]
  {Z : Singularity k R} {W : Singularity k S}
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 9900


open ContactDescent.Small.SelectedCells.FiniteTw
open HHPrimitive.Anchor.Local.NativeMiddle (specified)
open DiagonalOrdinary

/-- The objectwise COS unit theorem is needed only for the two
integer strings of shifts, on the actual Hom complexes. -/
def UnitAt (h : Type) [Field h] : Prop :=
  ∀ {A : Type} {H : Incidence A ShiftRows.Slot.{0}} {g : A → ℤ}
    {u : ShiftRows.Slot.{0} → A} {m : Ops h A} (W : Objectwise H g u m),
    ∃ L : Table.{0,0,0} h ShiftRows.Slot.{0}, Nonempty (Composable.UnitData (Confine.grid L) W)

omit [CharZero h] [Uncountable h] in
theorem to_slots (p : COSmany h) : UnitAt h := by
  intro A H g u m W
  obtain ⟨C,X,⟨r⟩⟩ := p W
  exact ⟨C.dg.full X,⟨Confine.data r⟩⟩

/-- A remaining target requirement, only for small object sets. -/
def YonedaAt (h : Type) [Field h] : Prop :=
  ∀ L : Table.{0,0,0} h ShiftRows.Slot.{0},
    ∃ M : Category.{0,0,1} h,
      Nonempty (L.Embedding M.dg) ∧ M.dg.Pretriangulated ∧ Table.Karoubi.closed M.dg

/-- Single-input requirements other than the small dg envelope. -/
structure Data (E : Equation k I R) (F : Equation k J S) (M : Morse k)
    (Z : Singularity k R) (h l : Type) (K : Type z)
    [Field h] [CharZero h] [Field l] [CharZero l] [Field K] [LinearOrder K] where
  lh : ∀ Y : Live k, LHAt Y (chosenBasis Y)
  left : (E.split M).OperatorAt
  right : (F.split M).OperatorAt
  mixed : ∀ {T : Z.supported.Obj}
      (s : ShiftRows Z.supported Z.marked T), ShiftRows.Native.ObjectLH s
  roots : Block.RootCondition h
  charts : GeometricAt h
  unit : UnitAt h
  adj : COSat h
  modules : FreeModels h
  G : Hoch.Standard.{0,0} h
  μ : Star.Analytic K l
  scalar : l →+* h
  cf : Unsuspend.PropositionA5 μ (fixedLabels (E.split M).residual) ((E.split M).normalized.ordered l)
  ex : Kadeishvili.{0,0} h
  al : Crossing.{0,0} h
  cmp : Uniqueness.{0,0} h
  cos : Graph.COS41.{0,0} h
  dr : (E.split M).o.isSome = true → DRComponentInput h (E.split M).residual
  dr' : DR22 ((E.split M).normalized.ordered h) (fixedLabels (E.split M).residual)
    (width (E.split M).residual)
  ch : ChevalleyOpen k
  nul : Moser.InverseLimit.AffineNullstellensatz k

variable (E : Equation k I R) (F : Equation k J S) (M : Morse k)
    (src : BRTVon Z) (tgt : BRTVon W) (roots : Block.RootCondition k)
    (d : Data E F M Z h l K) (small : YonedaAt h)

include src tgt d small in
/-- Direct application on the original arbitrary equations through
the confined objects. Neither the universal mixed functor nor its
target needs a Yoneda functor on a large category. -/
theorem profile (p : OnPerfect W.supported Z.supported) : E.OriginalProfile F M := by
  let P := E.split M
  let Q := F.split M
  have np := E.split_nz M
  have nq := F.split_nz M
  obtain ⟨X⟩ := (P.both_charts Z src (E.chart M) np _ rfl).1
  obtain ⟨X'⟩ := (Q.both_charts W tgt (F.chart M) nq _ rfl).1
  let A := P.operatorRecord d.left
  let B := Q.operatorRecord d.right
  let mid := specified k d.lh
  obtain ⟨T,a⟩ := X.selected_normalized X' np nq p
  obtain ⟨mix⟩ := ShiftRows.Native.obtains a.rows.some (d.mixed a.rows.some)
  obtain ⟨q,_⟩ := a.with_answers A B
    (ContactDescent.Small.field ∅) (ContactDescent.Small.count Set.countable_empty)
    (Sequential.universal d.roots) mid _ mix.projection mix.shape
  let V := leftOver P Q A B q
  let U := rightOver P Q A B q
  have nv : V.potential ≠ 0 :=
    P.regularSplit.nz_after q.p.base.subtype q.p.ι q.p.U.f
      (first_return P Q A B q) (P.preserves_nonzero np)
  have nu : U.potential ≠ 0 :=
    Q.regularSplit.nz_after q.p.base.subtype q.p.ι q.p.V.f
      (second_return P Q A B q) (Q.preserves_nonzero nq)
  letI : IsLocalRing (Hyp V.potential) := quotient_local _ (full_order V)
  letI : IsLocalRing (Hyp U.potential) := quotient_local _ (full_order U)
  obtain ⟨Z₀,bs⟩ := d.charts _ nv (full_order V)
  obtain ⟨Z₁,bt⟩ := d.charts _ nu (full_order U)
  obtain ⟨L,⟨u⟩⟩ := d.unit q.p.all_rows
  obtain ⟨D,⟨Y⟩,hc,idc⟩ := small L
  obtain ⟨_,par,c⟩ := through_mixed P Q A B q Z₀ Z₁ AlgEquiv.refl AlgEquiv.refl bs bt
    (Confine.raiseCat L) D (Confine.mark L) (Confine.push Y) hc idc u
    d.adj (d.modules.each Z₀ D) (d.modules.each Z₁ D)
    np nq (fun _ => sqrt_neg d.roots) d.G d.μ d.scalar d.cf (Q.normalized.ordered h)
    (Kadeishvili.existence d.ex) (Crossing.transport d.al) d.cmp d.cos d.dr d.dr' d.ch d.nul
  exact (E.profile_iff F M).mpr ⟨c,(P.parity_iff Q).mpr par⟩

#print axioms to_slots
#print axioms profile
end HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small
end
