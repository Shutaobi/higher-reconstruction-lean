import HigherReconstruction.JNLift
import HigherReconstruction.FGForward
import HigherReconstruction.JHBase

/-!
# The same equation has a singular closed stalk
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing Depth
universe u
variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R] (h : Hyp S R)
  [IsLocalRing S] [IsLocalRing R] [IsDomain R]

set_option maxHeartbeats 620000
set_option maxRecDepth 4500

theorem Hyp.closed_singular (h₂ : h.w ∈ maximalIdeal S ^ 2) :
    ¬ regularSystem (maximalIdeal R) := by
  let p := maximalIdeal R
  letI := localPrime p (loc p)
  let ι := algebraMap R (loc p)
  have inj : Function.Injective ι := IsLocalization.injective (loc p) p.primeCompl_le_nonZeroDivisors
  have onto : Function.Surjective ι := by
    intro z
    obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj p.primeCompl z
    have u : IsUnit (b : R) := notMem_maximalIdeal.mp b.property
    obtain ⟨d,hd⟩ := u.exists_right_inv
    change z * ι b = ι a at he
    refine ⟨a*d,?_⟩
    rw [map_mul,←he,mul_assoc,←map_mul,hd,map_one,mul_one]
  letI : Algebra S (loc p) := (ι.comp (algebraMap S R)).toAlgebra
  let cut : Hyp S (loc p) := {
    w := h.w
    reg := h.reg
    onto := onto.comp h.onto
    zero := fun x => (map_eq_zero_iff ι inj).trans (h.zero x) }
  rintro ⟨l,g,r⟩
  exact cut.tangent l g r h₂

#print axioms Hyp.closed_singular
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open FiniteQuotient FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open IsLocalRing ResidueDual.Node.Chart OneCurve.Four
variable {k I R : Type} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsDomain R] (E : Equation k I R)

include E in
/-- No nonzero-contraction or indecomposability premise is needed. -/
theorem equation_singular :
    ¬ regularSystem (maximalIdeal R) := by
  letI := ambientAlgebra E
  exact (hyp E).closed_singular E.sing

#print axioms equation_singular
end HigherReconstruction.PeifferBar.Adjoined.Modifying

