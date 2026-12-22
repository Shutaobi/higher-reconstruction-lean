import HigherReconstruction.MSLeg
import HigherReconstruction.MOOrder

/-! Use only the same original two finite MF models and their literal
embeddings. In particular the free module comparison and density on
the source and target are *theorems*, not pairwise input. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.NCCRData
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
  {E : Equation k I R} (X : NCCRData E M)
  (K : Cat.Perfect.{0,1} k) (iw : NCCR.IW.Criterion k)
  (m : Morse k)

open Characteristic.K.HExt.Polar
open HHPrimitive.Anchor (Live)
open HHPrimitive.Anchor.Local (chosenBasis)
open HHPrimitive.Anchor.Local.NativeMiddle (LHAt)
attribute [local instance] Original.add Original.mod Original.finite
universe z

structure Initial where
  sources :
    letI := X.finite
    Original E M K m
  duality :
    letI := noetherian E
    letI := X.finite
    letI := X.noFree
    let A := X.order
    letI : Algebra k A.S := X.coeff
    letI : IsScalarTower k A.S R := X.base
    letI : Module A.S M := X.action
    letI : IsScalarTower A.S R M := X.tower
    letI : IsScalarTower k A.S M := X.scalar
    Order.Laws A X.model

variable (x : X.Initial K m) (bcl : NCCR.BCL.BraunChuangLazarev k)

def station : X.References K m := by
  letI := X.finite
  exact ⟨x.sources.common,x.duality⟩

variable {I' U N : Type} [CommRing U] [Algebra k U] [IsLocalRing U] [IsDomain U]
    [AddCommGroup N] [Module U N] [Module k N] [IsScalarTower k U N]
    [IsAdicComplete (maximalIdeal U) U] [Fintype I'] [DecidableEq I']
    {F : Equation k I' U} (Y : NCCRData F N)
    (y : Y.Initial K m)
    (φ : (C R M).A k ≃ₐ[k] (C U N).A k)
    {h l : Type} {L : Type z} [Field h] [CharZero h] [Uncountable h] [Field l] [CharZero l]
    [Field L] [LinearOrder L]

set_option maxHeartbeats 7500000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 350000

theorem marked_mf :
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
    ∀ d : Split.Direct.Data E F m x.sources.original.singular h l L,
    let a := X.install_named K iw m (X.station K m x) bcl d.lh
    let b := Y.install_named K iw m (Y.station K m y) bcl d.lh
    (letI := A.active; COS.HasEnvelope a.1.transfer.M a.1.transfer.m) →
    (fullOver ((C R M).data k) ((C U N).data k) φ ↔
      windowOver ((C R M).data k) ((C U N).data k) φ) ∧
    (fullOver ((C R M).data k) ((C U N).data k) φ ↔ a.1.corresponds b.1 φ) ∧
    (a.1.corresponds b.1 φ →
      Nonempty (Cat.Path x.sources.sg y.sources.sg) ∧
      Nonempty (Cat.Path
        (Cat.closedWorld x.sources.sg (x.sources.Γ (R ⧸ maximalIdeal R)))
        (Cat.closedWorld y.sources.sg (y.sources.Γ (U ⧸ maximalIdeal U)))) ∧
      E.OriginalProfile F m ∧ Fintype.card (E.pairIndex m) = Fintype.card (F.pairIndex m) ∧
      Fintype.card I = Fintype.card I' ∧ Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] U)) := by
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
  exact X.marked_analytic K iw m (X.station K m x) bcl Y
    (Y.station K m y) φ (h:=h) (l:=l) (L:=L)

end HigherReconstruction.PeifferBar.Adjoined.Modifying.NCCRData
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.NCCRData.Initial
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.NCCRData.station
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.NCCRData.marked_mf
