import HigherReconstruction.JHBase
import HigherReconstruction.JFSource

/-!
# §7.4 one four-variable equation supplies both the order and the Morse chart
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

variable [Fintype I] [IsLocalRing R] [IsDomain R]

/-- Extra hypotheses for the chosen one-curve pushforward. The
four-variable chart itself is E, not another quotient certificate.
Finite sections and canonical-bundle maps live in the cover. -/
structure Evidence {k I R : Type} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsDomain R] [Fintype I] (_ : Equation k I R)
    (M : Type) [AddCommGroup M] [Module R M] where
  four : Fintype.card I = 4
  normal : Height.Normal R
  sections : Sections R
  murayama : sections.Murayama
  vdb : sections.VdB M

variable {E} (X : Evidence E M)

namespace Evidence

def input : Input k R M := by
  letI := Series.finite_noetherian k I
  letI : IsDomain S₄ := NoZeroDivisors.to_isDomain _
  letI := ambientAlgebra E
  letI := tower E
  exact {
    S := S₄
    sys := by simpa only [X.four] using (Series.ambient k I)
    eqn := hyp E
    normal := X.normal
    res := residue E
    sections := X.sections
    murayama := X.murayama
    vdb := X.vdb }

theorem ambient : X.input.S = S₄ := rfl

attribute [local instance] Input.ring Input.quotient

theorem same_equation : (show S₄ from X.input.eqn.w) = E.F := rfl

theorem same_map (x : S₄) :
    E.coords (algebraMap X.input.S R x) = Ideal.Quotient.mk (Ideal.span {E.F}) x :=
  marked E x

theorem same_residue : X.input.res = residue E := rfl

#print axioms input
#print axioms ambient
#print axioms same_equation
#print axioms same_map
#print axioms same_residue
end Evidence
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four

