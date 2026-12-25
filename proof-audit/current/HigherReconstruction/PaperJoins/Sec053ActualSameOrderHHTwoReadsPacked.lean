import HigherReconstruction.PaperJoins.Sec053ActualNativeGammaSameOrderLift
import HigherReconstruction.PaperJoins.Sec053ActualNativeGammaSameOrderHH
import HigherReconstruction.PaperJoins.Sec053GenericMarkedHHTwoReadsPacked
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open FiniteQuotient FiniteQuotient.Standard D5Contact.Formal.Geometry ResidueDual
open CechSupport CechSupport.Lift.OriginalReductionPC CentreAtMCM
open FiniteQuotient.Recognition.Periodic IsLocalRing ResidueDual.Series
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite cechKModule51
universe u
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module k M] [IsScalarTower k R M] [IsAdicComplete (maximalIdeal R) R]

variable (P₀ : Pack k (Stable R M))
variable (l₀ : Lift (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) P₀.chart)

/-- The generic stable chart, not the expanded NCCR constructor, carries
the actual literal quotient reading. -/
def generic53LiteralNativeGammaPack : Pack k ((C R M).A k) where
  R := P₀.R
  chart := P₀.chart.reindex (actual (T:=R) (M:=M) k)

def generic53LiteralNativeGammaLift :
    Lift (actual (T:=R) (M:=M) k) (generic53LiteralNativeGammaPack P₀).chart := by
  let a := actual (T:=R) (M:=M) k
  refine ⟨l₀.t,l₀.mem,?_⟩
  have eq (v : Stable R M) :
      (generic53LiteralNativeGammaPack P₀).chart.q (a v) = P₀.chart.q v :=
    congrArg P₀.chart.q (a.symm_apply_apply v)
  exact (eq _).trans l₀.marked

/-- Both actual HH coefficient reads constructed on one generic Pack,
before specializing any of the geometric NCCR's field projections. -/
def generic53SameStablePackHHTwoReads
    : ActualHHMarkedTwoReads53 (FixedPhi.Ordinary.HH P₀.chart.actions 3) := by
  let F := P₀.chart
  let a := actual (T:=R) (M:=M) k
  let old := literalOriginalCechHHMark53 F l₀ 3
  let n := originalNativeGammaHHMarkDirect52 (generic53LiteralNativeGammaLift P₀ l₀)
  exact ⟨FixedPhi.Ordinary.HH (F.reindex a).actions 3,
    _, _, F.phiStar (F.reindex a) a 3, old, n⟩

variable (A : Order k R M)

def original53SameOrderHHTwoReads
    : ActualHHMarkedTwoReads53 (FixedPhi.Ordinary.HH A.pack.chart.actions 3) :=
  generic53SameStablePackHHTwoReads A.pack A.supporting

#print axioms generic53SameStablePackHHTwoReads
#print axioms original53SameOrderHHTwoReads
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
