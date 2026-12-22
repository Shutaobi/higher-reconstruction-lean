import HigherReconstruction.MJCurve
import HigherReconstruction.MKOrigin
import HigherReconstruction.KIGate
import HigherReconstruction.KFLeg
import HigherReconstruction.HHBCLocalization

/-!
# The identical ordinary Booth component at M and residue on the common model

The comparison used for the generator and the comparison used for
the point now have exactly the same fully faithful module embedding.
Both directions consume literal original/normalized cokernels, not
a preassembled quotient zigzag or preselected H⁰ label.
-/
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

def fromNormalized :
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
  ∀ {V : Type} [AddCommGroup V] [Module R V] [Module.Finite R V]
    {e : V ≃ₗ[R] (R × M)} (free : FreeComponent K e)
    (p : Models E free.sg free.Γ)
    (_ : NCCR.Input ((C R M).data k))
    (_ : NCCR.BCL.BraunChuangLazarev k)
    (_ : A.ARAt X.model) (_ : A.stacksAt)
    (rep : Cat.Rep k R free.sg.O)
    (_ : rep.StableEnd free.sg.G)
    (_ : rep.Takahashi free.sg.G)
    (_ : p.Normalization m),
    Σ i : X.Comparisons, i.Arm K iw E m := by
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
  intro _ V _ _ _ e free p kad bcl ar ld rep stable ord sf
  have c : ProbeModel.Orlov A.eqn free.sg free.Γ := p.source
  let r : Order.OnQuotient A X.model K e := ⟨free,c,kad,NCCR.BCL.restriction ((C R M).data k) bcl,ar,ld⟩
  exact ⟨r.generator.raw,⟨r.generator.realized iw,rep,stable,ord,p.normalized m sf⟩⟩


end HigherReconstruction.PeifferBar.Adjoined.Modifying.NCCRData

end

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

def fromNormalized :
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
    (p : Models E free.sg free.Γ)
    (_ : NCCR.Input ((C R M).data k))
    (_ : NCCR.BCL.BraunChuangLazarev k)
    (_ : A.ARAt (X.model t)) (_ : A.stacksAt)
    (rep : Cat.Rep k R free.sg.O)
    (_ : rep.StableEnd free.sg.G)
    (_ : rep.Takahashi free.sg.G)
    (_ : p.Normalization m)
    (_ : ¬ Isolated R → Blocks.Provides M A.res),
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
  intro _ V _ _ _ e free p kad bcl ar ld rep stable ord sf original
  have c : ProbeModel.Orlov A.eqn free.sg free.Γ := p.source
  let r : Order.OnQuotient A (X.model t) K e := ⟨free,c,kad,NCCR.BCL.restriction ((C R M).data k) bcl,ar,ld⟩
  exact ⟨r.generator.raw,original,⟨r.generator.realized iw,rep,stable,ord,p.normalized m sf⟩⟩


end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence

end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.NCCRData.fromNormalized
#print axioms HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.Evidence.fromNormalized
