import HigherReconstruction.JKCompare

/-!
# §7.4 marked original input only off the isolated locus; one raw Brown–Wemyss list
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
open FiniteQuotient FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] (E : Equation k I R)
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
local notation "S₄" => MvPowerSeries I k

open HHPrimitive COS Periodic FiniteQuotient.Standard
open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff PCDual.GZ.Jacobi
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)
open HHBarMap HHBarMap.DGSide PeriodFold Fibre.MF PeifferLinear PeifferBridge TwoTerm
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
set_option maxRecDepth 16000
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 360000
variable [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R] [IsDomain R]
  [IsAdicComplete (maximalIdeal R) R] [Module k M] [IsScalarTower k R M]
  {E} (X : Evidence E M) (t : IW223.{0})
  (K : Cat.Perfect.{0,1} k) (iw : NCCR.IW.Criterion k)
  (m : Morse k) (P : PointRecovery.Morita.Hoch.Panels.{0,0,1} k)
namespace Evidence

variable {I' U N : Type} [CommRing U] [Algebra k U] [IsLocalRing U] [IsDomain U]
    [AddCommGroup N] [Module U N] [Module k N] [IsScalarTower k U N]
    [IsAdicComplete (maximalIdeal U) U] [Fintype I'] [DecidableEq I']
    {F : Equation k I' U} (Y : Evidence F N)
    (x : X.Marked t K iw m P) (y : Y.Marked t K iw m P)
    (φ : Stable R M ≃ₐ[k] Stable U N)
    (cos :
        letI := noetherian E
        letI := X.input.finite
        letI := X.input.noFree
        let A := X.order t
        letI : Algebra k A.S := X.input.coeff
        letI : IsScalarTower k A.S R := X.input.base
        letI : Module A.S M := X.input.action
        letI : IsScalarTower A.S R M := X.input.tower
        letI : IsScalarTower k A.S M := X.input.scalar
        x.envelope) (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (brown : ¬ Isolated R → Single.Listed k (Stable R M))

include cos ch nul brown in
theorem read_marked :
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
    (Isolated R ↔ Isolated U) ∧ (fullOver ((C R M).data k) ((C U N).data k) (OneCurve.stated φ) ↔
        x.bridge.corresponds y.bridge (OneCurve.stated φ)) ∧
    (∃ ψ : (C R M).A k ≃ₐ[k] (C U N).A k, OneCurve.Origin φ ψ ∧
      fullOver ((C R M).data k) ((C U N).data k) ψ ∧ x.bridge.corresponds y.bridge ψ) ∧
    Nonempty (Cat.Path x.realized.world y.realized.world) ∧
    Nonempty (Cat.Path (Cat.closedWorld x.realized.world x.realized.residue)
      (Cat.closedWorld y.realized.world y.realized.residue)) ∧ E.ReadPoint F m := by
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
  have β : ¬ Isolated U → Single.Listed k (Stable U N) := fun hn =>
    listed_change φ (brown (fun h => hn ((OneCurve.shared A B φ).mp h)))
  have v := (x.install nul brown).read (y.install nul β) φ cos ch nul brown
  exact ⟨v.1,v.2.1.1,v.2.1.2,v.2.2⟩

include cos ch nul brown in
theorem reconstruct_marked (s : E.ReadPoint F m → E.ResidualContact F m) :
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
    (Isolated R ↔ Isolated U) ∧ (fullOver ((C R M).data k) ((C U N).data k) (OneCurve.stated φ) ↔
        x.bridge.corresponds y.bridge (OneCurve.stated φ)) ∧
    (∃ ψ : (C R M).A k ≃ₐ[k] (C U N).A k, OneCurve.Origin φ ψ ∧
      fullOver ((C R M).data k) ((C U N).data k) ψ ∧ x.bridge.corresponds y.bridge ψ) ∧
    Nonempty (Cat.Path x.realized.world y.realized.world) ∧ E.ReadPoint F m ∧
    Fintype.card (E.pairIndex m) = Fintype.card (F.pairIndex m) ∧
    Characteristic.K.HExt.Polar.Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] U) := by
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
  have β : ¬ Isolated U → Single.Listed k (Stable U N) := fun hn =>
    listed_change φ (brown (fun h => hn ((OneCurve.shared A B φ).mp h)))
  have v := (x.install nul brown).reconstruct (y.install nul β) φ cos ch nul brown s
  exact ⟨v.1,v.2.1.1,v.2.1.2,v.2.2⟩

#print axioms read_marked
#print axioms reconstruct_marked
end Evidence
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four

