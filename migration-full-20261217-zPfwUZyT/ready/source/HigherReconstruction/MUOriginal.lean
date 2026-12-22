import HigherReconstruction.MSLeg
import HigherReconstruction.MPCurve

/-! Use only the same original two finite MF models and their literal
embeddings. In particular the free module comparison and density on
the source and target are *theorems*, not pairwise input. -/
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
attribute [local instance] Original.add Original.mod Original.finite
universe z

structure Initial where
  sources :
    letI := noetherian E
    letI := X.input.finite
    Original E M K m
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

variable (x : X.Initial t K m) (bcl : NCCR.BCL.BraunChuangLazarev k)

def station : X.References t K m := by
  letI := noetherian E
  letI := X.input.finite
  exact ⟨x.sources.common,x.duality,x.original⟩

variable {I' U N : Type} [CommRing U] [Algebra k U] [IsLocalRing U] [IsDomain U]
    [AddCommGroup N] [Module U N] [Module k N] [IsScalarTower k U N]
    [IsAdicComplete (maximalIdeal U) U] [Fintype I'] [DecidableEq I']
    {F : Equation k I' U} (Y : Evidence F N)
    (y : Y.Initial t K m)
    (φ : Stable R M ≃ₐ[k] Stable U N)
    {h l : Type} {L : Type z} [Field h] [CharZero h] [Uncountable h] [Field l] [CharZero l]
    [Field L] [LinearOrder L]

set_option maxHeartbeats 7500000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 350000

theorem ordinary_mf :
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
    ∀ d : Split.Direct.Data E F m x.sources.original.singular h l L,
    let a := X.install_named t K iw m (X.station t K m x) bcl d.lh
    let b := Y.install_named t K iw m (Y.station t K m y) bcl d.lh
    (letI := A.active; COS.HasEnvelope a.bridge.transfer.M a.bridge.transfer.m) →
    (¬ Isolated R → Single.Listed k (Stable R M)) →
    (Isolated R ↔ Isolated U) ∧
      (fullOver ((C R M).data k) ((C U N).data k) (OneCurve.stated φ) ↔
        a.bridge.corresponds b.bridge (OneCurve.stated φ)) ∧
      (∃ ψ : (C R M).A k ≃ₐ[k] (C U N).A k, OneCurve.Origin φ ψ ∧
        fullOver ((C R M).data k) ((C U N).data k) ψ ∧ a.bridge.corresponds b.bridge ψ) ∧
      Nonempty (Cat.Path x.sources.sg y.sources.sg) ∧
      Nonempty (Cat.Path
        (Cat.closedWorld x.sources.sg (x.sources.Γ (R ⧸ maximalIdeal R)))
        (Cat.closedWorld y.sources.sg (y.sources.Γ (U ⧸ maximalIdeal U)))) ∧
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
  exact X.ordinary_analytic t K iw m (X.station t K m x) bcl Y
    (Y.station t K m y) φ (h:=h) (l:=l) (L:=L)

end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence.Initial
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence.station
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence.ordinary_mf
