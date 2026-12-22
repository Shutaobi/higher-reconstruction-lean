import HigherReconstruction.JHInput

/-!
# §7.4 the constructed order, support and factorization on exactly those coordinates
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

variable [Fintype I] [IsLocalRing R] [IsDomain R] [IsAdicComplete (maximalIdeal R) R]
  [Module k M] [IsScalarTower k R M]
  {E} (X : Evidence E M) (t : IW223.{0})

namespace Evidence

def order : letI := noetherian E; Order k R M := by
  letI := noetherian E
  exact X.input.order t

theorem order_equation :
    letI := noetherian E
    (show S₄ from (X.order t).eqn.w) = E.F := by
  letI := noetherian E
  exact X.same_equation

theorem order_map (x : S₄) :
    letI := noetherian E
    E.coords (algebraMap (X.order t).S R x) = Ideal.Quotient.mk (Ideal.span {E.F}) x := by
  letI := noetherian E
  exact X.same_map x

theorem order_residue : letI := noetherian E; (X.order t).res = residue E := by
  letI := noetherian E
  exact X.same_residue

/-- This is the very matrix factorization whose frame presents the
specified module; in particular its potential term is E.F. -/
def model :
    letI := noetherian E
    letI := X.input.finite
    letI : Module (X.order t).S M := X.input.action
    (X.order t).Model := by
  letI := noetherian E
  letI := X.input.finite
  letI : Module (X.order t).S M := X.input.action
  exact X.input.model t

include X t in
theorem support (P : Ideal R) [P.IsPrime] :
    letI := noetherian E
    ResidueDual.Series.supportIdeal R ((Standard.C R M).A k) ≤ P ↔ ¬regularSystem P := by
  letI := noetherian E
  letI := X.input.finite
  exact support_system (X.order t).eqn (X.order t).sys (X.order t).mcm k (X.order t).bounds P

include X t in
theorem isolated : Module.Finite k ((Standard.C R M).A k) ↔ Isolated R := by
  letI := noetherian E
  letI := X.input.finite
  exact isolated_generator (X.order t).eqn (X.order t).sys (X.order t).mcm k (X.order t).bounds (X.order t).res

#print axioms order
#print axioms order_equation
#print axioms order_map
#print axioms order_residue
#print axioms model
#print axioms support
#print axioms isolated
end Evidence
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four

