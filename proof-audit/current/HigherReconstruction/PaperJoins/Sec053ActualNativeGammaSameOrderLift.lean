import HigherReconstruction.PaperJoins.Sec053LiteralOriginalParameterMarkedHHSquare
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
    (A : Order k R M)

/-- Use the very chart of the original NCCR's stable quotient, reindexed by
its own literal ordinary H0 equivalence, not another chosen chart. -/
def original53LiteralNativeGammaPack : Pack k ((C R M).A k) where
  R := A.pack.R
  chart := A.pack.chart.reindex (actual (T:=R) (M:=M) k)

def original53LiteralNativeGammaLift :
    Lift (actual (T:=R) (M:=M) k) (original53LiteralNativeGammaPack A).chart := by
  let l := A.supporting
  let a := actual (T:=R) (M:=M) k
  refine ⟨l.t,l.mem,?_⟩
  have eq (v : Stable R M) :
      (original53LiteralNativeGammaPack A).chart.q (a v) = A.pack.chart.q v :=
    congrArg A.pack.chart.q (a.symm_apply_apply v)
  exact (eq _).trans l.marked

#print axioms original53LiteralNativeGammaLift
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
