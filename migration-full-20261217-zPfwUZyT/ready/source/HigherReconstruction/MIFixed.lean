import HigherReconstruction.DiagonalSelectedTwMarkedSupport
import HigherReconstruction.JNStage
import HigherReconstruction.MHFromCut

/-!
# From fixed-mark derived quotient to a realized pair, then full descent
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
universe z
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
local notation "Γ" => Module.End R (R × M)
local notation "V" => R × M
local notation "Vᵛ" => Module.Dual R (R × M)


open ResidueDual ResidueDual.Series Fibre Fibre.Frame Odd
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

namespace Order
variable (A : Order k R M) [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [IsAdicComplete (maximalIdeal R) R]
  [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M]
  (G : A.Model)

local notation "φ₀" => (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M)
local notation "Q₀" => A.pack.chart
set_option maxRecDepth 14000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000

open HHBarMap HHBarMap.DGSide PeriodFold MF PeifferLinear PeifferBridge TwoTerm
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

namespace Unmarked
variable {A G} (i : A.Unmarked G)
  (K : Cat.Perfect.{0,1} k) (iw : NCCR.IW.Criterion k)
  [IsEmpty (Corner R M)]

variable {U N : Type} [CommRing U] [Algebra k U] [IsLocalRing U]
  [IsNoetherianRing U] [IsDomain U] [AddCommGroup N] [Module U N]
  [Module.Finite U N] [Module k N] [IsScalarTower k U N]
  [IsAdicComplete (maximalIdeal U) U] {B : Order k U N}
  [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S U]
  [IsScalarTower B.S U N] [IsScalarTower k B.S N] {J : B.Model}
  (j : B.Unmarked J)
  [IsEmpty (Corner U N)]
  (cos : letI := A.active; COS.HasEnvelope i.transfer.M i.transfer.m)
  (φ : (C R M).A k ≃ₐ[k] (C U N).A k)
open ResidueDual.Node.Chart Characteristic.K.HExt.Polar
variable [CharZero k] {I J' : Type}
  [Fintype I] [Fintype J'] [DecidableEq I] [DecidableEq J']
  (E : Equation k I R) (F : Equation k J' U) (m : Morse k)

/-- One actual Booth realization together with the support and
presentation data for its own residue object, not a comparison of
the two inputs. In particular this has no SplitFrame or point
recovery panels. -/
structure Arm where
  realized : i.Realized K iw
  rep : Cat.Rep k R realized.world.O
  stable : rep.StableEnd realized.world.G
  order : rep.Takahashi realized.world.G
  raw : BRTV.Source.Raw (E.split m) (E.chart m) realized.world.B realized.residue

/-- The normalized comparison itself supplies the upper and lower
support bounds. In particular no module action on a choice of syzygy
and no separate nonvanishing argument are assumed. -/
theorem Arm.support {i : A.Unmarked G} {K : Cat.Perfect.{0,1} k} {iw : NCCR.IW.Criterion k}
    {E : Equation k I R} {m : Morse k} (u : i.Arm K iw E m) :
    u.rep.nf u.realized.residue = {maximalIdeal R} := by
  let D := E.split m
  let e := E.chart m
  let R₀ : Split.Direct.Representatives u.raw.singular := {
    O := u.realized.world.O
    L := u.realized.world.G
    z := u.realized.world.B
    x := u.realized.residue
    rep := u.rep
    at_point := u.raw.original
    sign := u.raw.cones
    stable := u.stable
    order := u.order }
  let A₀ : BRTV.Singularity.FullSource (BRTV.Source.presentation D e) u.raw.singular :=
    ⟨u.raw.orlov,u.raw.coker,u.raw.pv⟩
  exact R₀.marked_support A₀ (D.preserves_nonzero (E.split_nz m)) D.normalized.chart.h
    D.normalized.full_splits

/-- Restrict the given full world by its intrinsic finite test. -/
def Arm.cut {i : A.Unmarked G} {K : Cat.Perfect.{0,1} k} {iw : NCCR.IW.Criterion k}
    {E : Equation k I R} {m : Morse k} (u : i.Arm K iw E m) :
    Cat.Path u.realized.world.finite (Cat.closedWorld u.realized.world u.realized.residue) := by
  letI := (BRTV.Source.presentation (E.split m) (E.chart m)).residue_finite (E.split m).normalized.chart.h
  have eq : u.realized.world.G.FiniteEnd k = u.realized.world.G.thickOf u.realized.residue := by
    funext z
    apply propext
    rw [Cat.Rep.finite_support u.stable,u.order,u.support]
  change Cat.Path (u.realized.world.B.full (u.realized.world.G.FiniteEnd k)).world _
  rw [eq]
  exact .refl _

variable (x : i.Arm K iw E m) (y : j.Arm K iw F m)
  {h l : Type} {L : Type z} [Field h] [CharZero h] [Field l] [CharZero l]
  [Field L] [LinearOrder L]
  (W : E.TransferLaws F m x.raw h l L)

set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 260000

include W cos in
theorem fixed_cut :
    (fullOver ((C R M).data k) ((C U N).data k) φ ↔
      windowOver ((C R M).data k) ((C U N).data k) φ) ∧
    (fullOver ((C R M).data k) ((C U N).data k) φ ↔ i.corresponds j φ) ∧
    (i.corresponds j φ →
      Nonempty (Cat.Path x.realized.world y.realized.world) ∧
      Nonempty (Cat.Path (Cat.closedWorld x.realized.world x.realized.residue)
        (Cat.closedWorld y.realized.world y.realized.residue)) ∧
      E.OriginalProfile F m ∧ Fintype.card (E.pairIndex m) = Fintype.card (F.pairIndex m) ∧
      Fintype.card I = Fintype.card J' ∧ Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] U)) := by
  have roots := rootCondition W.nul
  refine ⟨i.window j iw roots cos φ,i.higher j iw roots cos φ,fun a => ?_⟩
  have full := (i.higher j iw roots cos φ).mpr a
  obtain ⟨p⟩ := i.same_arrow K iw j φ x.realized y.realized full
  let q := (x.cut.symm.comp p.finite).comp y.cut
  have r := E.via_closed F m x.raw y.raw W q
  have h₀ := r.1
  have par := ((E.split m).parity_iff (F.split m)).mp h₀.2
  have c := ((E.profile_iff F m).mp h₀).1
  have pairs := (E.split m).pair_count (F.split m) (E.chart m) (F.chart m) A.dim B.dim roots par c
  exact ⟨⟨p⟩,⟨q⟩,h₀,pairs,r.2.2.2 A.dim B.dim⟩

end Unmarked
end Order
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end

/-! The chosen equation really is the ambient equation used to build
this NCCR datum; the ordinary marked window and the Postnikov line
are on that datum’s original h-adjunction. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
universe z
open FiniteQuotient FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Fintype I] [IsLocalRing R] [IsDomain R]
  {E : Equation k I R}
set_option maxRecDepth 7000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 155000
local notation "S₄" => MvPowerSeries I k

open HHPrimitive COS Periodic FiniteQuotient.Standard
open HHBarMap HHBarMap.DGSide PeriodFold Fibre.MF PeifferLinear PeifferBridge TwoTerm
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 360000
variable [IsAdicComplete (maximalIdeal R) R] [Module k M] [IsScalarTower k R M]
  (X : NCCRData E M)
namespace NCCRData


variable {I' U N : Type} [CommRing U] [Algebra k U] [IsLocalRing U] [IsDomain U]
    [AddCommGroup N] [Module U N] [Module k N] [IsScalarTower k U N]
    [IsAdicComplete (maximalIdeal U) U] [Fintype I']
    {F : Equation k I' U} (Y : NCCRData F N)
    (φ : (C R M).A k ≃ₐ[k] (C U N).A k)
    (i : X.Comparisons) (j : Y.Comparisons)
    (K : Cat.Perfect.{0,1} k) (iw : NCCR.IW.Criterion k) (m : Morse k)
    (cos :
      letI := noetherian E
      letI := X.finite
      letI := X.noFree
      let A := X.order
      letI : Algebra k A.S := X.coeff
      letI : IsScalarTower k A.S R := X.base
      letI : Module A.S M := X.action
      letI : IsScalarTower A.S R M := X.tower
      letI : IsScalarTower k A.S M := X.scalar
      letI := A.active
      COS.HasEnvelope i.transfer.M i.transfer.m)

variable [CharZero k] [DecidableEq I] [DecidableEq I']
  {h l : Type} {L : Type z} [Field h] [CharZero h] [Field l] [CharZero l]
  [Field L] [LinearOrder L]

include cos in
theorem concrete_fixed :
    letI := noetherian E
    letI := X.finite
    letI := X.noFree
    let A := X.order
    letI : Algebra k A.S := X.coeff
    letI : IsScalarTower k A.S R := X.base
    letI : Module A.S M := X.action
    letI : IsScalarTower A.S R M := X.tower
    letI : IsScalarTower k A.S M := X.scalar
    letI := noetherian F
    letI := Y.finite
    letI := Y.noFree
    let B := Y.order
    letI : Algebra k B.S := Y.coeff
    letI : IsScalarTower k B.S U := Y.base
    letI : Module B.S N := Y.action
    letI : IsScalarTower B.S U N := Y.tower
    letI : IsScalarTower k B.S N := Y.scalar
    ∀ (x : i.Arm K iw E m) (y : j.Arm K iw F m),
      E.TransferLaws F m x.raw h l L →
    (fullOver ((C R M).data k) ((C U N).data k) φ ↔
      windowOver ((C R M).data k) ((C U N).data k) φ) ∧
    (fullOver ((C R M).data k) ((C U N).data k) φ ↔ i.corresponds j φ) ∧
    (i.corresponds j φ →
      Nonempty (Cat.Path x.realized.world y.realized.world) ∧
      Nonempty (Cat.Path (Cat.closedWorld x.realized.world x.realized.residue)
        (Cat.closedWorld y.realized.world y.realized.residue)) ∧
      E.OriginalProfile F m ∧ Fintype.card (E.pairIndex m) = Fintype.card (F.pairIndex m) ∧
      Fintype.card I = Fintype.card I' ∧ Characteristic.K.HExt.Polar.Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] U)) := by
  letI := noetherian E
  letI := X.finite
  letI := X.noFree
  let A := X.order
  letI : Algebra k A.S := X.coeff
  letI : IsScalarTower k A.S R := X.base
  letI : Module A.S M := X.action
  letI : IsScalarTower A.S R M := X.tower
  letI : IsScalarTower k A.S M := X.scalar
  letI := noetherian F
  letI := Y.finite
  letI := Y.noFree
  let B := Y.order
  letI : Algebra k B.S := Y.coeff
  letI : IsScalarTower k B.S U := Y.base
  letI : Module B.S N := Y.action
  letI : IsScalarTower B.S U N := Y.tower
  letI : IsScalarTower k B.S N := Y.scalar
  exact fun x y W => i.fixed_cut (K:=K) (iw:=iw) (j:=j) (cos:=cos) (φ:=φ)
    (E:=E) (F:=F) (m:=m) (x:=x) (y:=y) (W:=W)

end NCCRData
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked.Arm
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked.Arm.support
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked.Arm.cut
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked.fixed_cut
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.NCCRData.concrete_fixed
