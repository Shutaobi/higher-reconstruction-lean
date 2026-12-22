import HigherReconstruction.JICompare
import HigherReconstruction.JIPair

/-!
# §7.4 the two actual equations with the same one-curve data, to the residual point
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
    (x : X.Comparisons t K iw m P) (y : Y.Comparisons t K iw m P)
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
theorem read :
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
    (Isolated R ↔ Isolated U) ∧ x.Maps y φ ∧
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
  exact x.read y φ cos ch nul brown

include cos ch nul brown in
theorem reconstruct (s : E.ReadPoint F m → E.ResidualContact F m) :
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
    (Isolated R ↔ Isolated U) ∧ x.Maps y φ ∧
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
  exact x.reconstruct y φ cos ch nul brown s

#print axioms read
#print axioms reconstruct
end Evidence
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four

