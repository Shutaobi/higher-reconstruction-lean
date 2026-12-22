import HigherReconstruction.KJBase
import HigherReconstruction.KIGate
import HigherReconstruction.KFLeg
import HigherReconstruction.JKCompare

/-! Literal one-curve §7.4 specialization: this equation, this order, its actual cokernel. -/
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
  (m : Morse k) (P : PointRecovery.Morita.Hoch.Panels.{0,0,1} k)

def fromCoker :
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
  ∀ {V : Type} [AddCommGroup V] [Module R V] [Module.Finite R V]
    {e : V ≃ₗ[R] (R × M)} (free : FreeComponent K e)
    (_ : Models E free.sg free.Γ)
    (_ : NCCR.Input ((C R M).data k))
    (_ : NCCR.Restriction (presentation ((C R M).data k)) ((C R M).read k))
    (_ : A.ARAt (X.model t)) (_ : A.stacksAt)
    (rep : Cat.Rep k R free.sg.O)
    (_ : rep.Geometry free.sg.G (free.Γ (R ⧸ maximalIdeal R)))
    (_ : Cat.SplitFrame P (E.split m) free.sg (free.Γ (R ⧸ maximalIdeal R)))
    (_ : ¬ Isolated R → Blocks.Provides M A.res),
    X.Marked t K iw m P := by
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
  intro _ V _ _ _ e free p kad bcl ar ld rep pt sf original
  have c : ProbeModel.Orlov A.eqn free.sg free.Γ := p.source
  let r : Order.OnQuotient A (X.model t) K e := ⟨free,c,kad,bcl,ar,ld⟩
  exact r.generator.oneCurve iw E m P rep pt sf original

#print axioms fromCoker
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence
