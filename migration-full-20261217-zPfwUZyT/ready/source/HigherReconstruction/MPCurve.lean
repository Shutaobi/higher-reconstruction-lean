import HigherReconstruction.MNOriginal

/-! The actual one-curve construction uses a single LH law.
The argument is supplied for the named singularity before the two
ordinary transfers are constructed. No derived-quotient transfer,
chosen regular module, or point-comparison output is a premise. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve OneCurve.Four
open HHBarMap HHBarMap.DGSide PeriodFold Fibre.MF PeifferLinear PeifferBridge TwoTerm
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
set_option maxRecDepth 16000
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 360000
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R] [IsDomain R]
  [IsAdicComplete (maximalIdeal R) R] [Module k M] [IsScalarTower k R M]
  {E : Equation k I R} (X : Evidence E M) (t : IW223.{0})
  (K : Cat.Perfect.{0,1} k) (iw : NCCR.IW.Criterion k)
  (m : Morse k)

open Characteristic.K.HExt.Polar
open PCDual.GZ.Jacobi
open HHPrimitive.Anchor (Live)
open HHPrimitive.Anchor.Local (chosenBasis)
open HHPrimitive.Anchor.Local.NativeMiddle (LHAt)
attribute [local instance] Common.add Common.mod Common.finite
universe z

structure References where
  sources :
    letI := noetherian E
    letI := X.input.finite
    Common E M K m
  duality :
    letI := noetherian E
    letI := X.input.finite
    letI := X.input.noFree
    let A := X.order t
    letI : Algebra k A.S := X.input.coeff
    letI : IsScalarTower k A.S R := X.input.base
    letI : Module A.S M := X.input.action
    letI : IsScalarTower A.S R M := X.input.tower
    letI : IsScalarTower k A.S M := X.input.scalar
    Order.Laws A (X.model t)
  original :
    letI := noetherian E
    letI := X.input.finite
    letI := X.input.noFree
    let A := X.order t
    letI : Algebra k A.S := X.input.coeff
    letI : IsScalarTower k A.S R := X.input.base
    letI : Module A.S M := X.input.action
    letI : IsScalarTower A.S R M := X.input.tower
    letI : IsScalarTower k A.S M := X.input.scalar
    ¬ Isolated R → OneCurve.Blocks.Provides M A.res

variable (x : X.References t K m) (bcl : NCCR.BCL.BraunChuangLazarev k)

def install_named (lh : ∀ D : Live k, LHAt D (chosenBasis D)) :
    X.Cut t K iw m := by
  letI := noetherian E
  letI := X.input.finite
  letI := X.input.noFree
  let A := X.order t
  letI : Algebra k A.S := X.input.coeff
  letI : IsScalarTower k A.S R := X.input.base
  letI : Module A.S M := X.input.action
  letI : IsScalarTower A.S R M := X.input.tower
  letI : IsScalarTower k A.S M := X.input.scalar
  letI := A.active
  exact X.fromNormalized t K iw m x.sources.free x.sources.comparison
    (NCCR.answered ((C R M).data k) lh) bcl x.duality.ar x.duality.ld
    x.sources.rep x.sources.stable x.sources.order x.sources.norm x.original

variable {I' U N : Type} [CommRing U] [Algebra k U] [IsLocalRing U] [IsDomain U]
    [AddCommGroup N] [Module U N] [Module k N] [IsScalarTower k U N]
    [IsAdicComplete (maximalIdeal U) U] [Fintype I'] [DecidableEq I']
    {F : Equation k I' U} (Y : Evidence F N)
    (y : Y.References t K m)
    (φ : Stable R M ≃ₐ[k] Stable U N)
    {h l : Type} {L : Type z} [Field h] [CharZero h] [Uncountable h] [Field l] [CharZero l]
    [Field L] [LinearOrder L]

set_option maxHeartbeats 7500000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 350000

theorem ordinary_analytic :
    letI := noetherian E
    letI := X.input.finite
    letI := X.input.noFree
    let A := X.order t
    letI : Algebra k A.S := X.input.coeff
    letI : IsScalarTower k A.S R := X.input.base
    letI : Module A.S M := X.input.action
    letI : IsScalarTower A.S R M := X.input.tower
    letI : IsScalarTower k A.S M := X.input.scalar
    letI := noetherian F
    letI := Y.input.finite
    letI := Y.input.noFree
    let B := Y.order t
    letI : Algebra k B.S := Y.input.coeff
    letI : IsScalarTower k B.S U := Y.input.base
    letI : Module B.S N := Y.input.action
    letI : IsScalarTower B.S U N := Y.input.tower
    letI : IsScalarTower k B.S N := Y.input.scalar
    ∀ d : Split.Direct.Data E F m x.sources.comparison.singular h l L,
    let a := X.install_named t K iw m x bcl d.lh
    let b := Y.install_named t K iw m y bcl d.lh
    (letI := A.active; COS.HasEnvelope a.bridge.transfer.M a.bridge.transfer.m) →
    (¬ Isolated R → Single.Listed k (Stable R M)) →
    (Isolated R ↔ Isolated U) ∧
      (fullOver ((C R M).data k) ((C U N).data k) (OneCurve.stated φ) ↔
        a.bridge.corresponds b.bridge (OneCurve.stated φ)) ∧
      (∃ ψ : (C R M).A k ≃ₐ[k] (C U N).A k, OneCurve.Origin φ ψ ∧
        fullOver ((C R M).data k) ((C U N).data k) ψ ∧ a.bridge.corresponds b.bridge ψ) ∧
      Nonempty (Cat.Path x.sources.free.sg y.sources.free.sg) ∧
      Nonempty (Cat.Path
        (Cat.closedWorld x.sources.free.sg (x.sources.free.Γ (R ⧸ maximalIdeal R)))
        (Cat.closedWorld y.sources.free.sg (y.sources.free.Γ (U ⧸ maximalIdeal U)))) ∧
      E.OriginalProfile F m ∧ Fintype.card (E.pairIndex m) = Fintype.card (F.pairIndex m) ∧
      Fintype.card I = Fintype.card I' ∧ Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] U) := by
  letI := noetherian E
  letI := X.input.finite
  letI := X.input.noFree
  let A := X.order t
  letI : Algebra k A.S := X.input.coeff
  letI : IsScalarTower k A.S R := X.input.base
  letI : Module A.S M := X.input.action
  letI : IsScalarTower A.S R M := X.input.tower
  letI : IsScalarTower k A.S M := X.input.scalar
  letI := noetherian F
  letI := Y.input.finite
  letI := Y.input.noFree
  let B := Y.order t
  letI : Algebra k B.S := Y.input.coeff
  letI : IsScalarTower k B.S U := Y.input.base
  letI : Module B.S N := Y.input.action
  letI : IsScalarTower B.S U N := Y.input.tower
  letI : IsScalarTower k B.S N := Y.input.scalar
  refine fun d cos brown => ?_
  let a := X.install_named t K iw m x bcl d.lh
  let b := Y.install_named t K iw m y bcl d.lh
  have W := Split.Direct.laws (X:=x.sources.free.sg) (i:=x.sources.free.Γ (R ⧸ maximalIdeal R))
    (E:=E) (F:=F) (m:=m) x.sources.marked d
  exact X.cut_curve t K iw m Y a b φ cos brown W

end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence.References
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence.install_named
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence.ordinary_analytic
