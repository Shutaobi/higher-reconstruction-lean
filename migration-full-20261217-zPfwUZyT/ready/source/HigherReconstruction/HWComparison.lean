import HigherReconstruction.HWLocal
import HigherReconstruction.HUComplete
import HigherReconstruction.D5GeoNormal
import HigherReconstruction.D5GeoRecognition

/-!
# The adic completion at the actual generic singular prime
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.GenericChart
open IsLocalRing Height.Prime FiniteQuotient.Recognition.Periodic
open scoped Classical
universe u
set_option maxRecDepth 4000
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 500000



open Chart GenericDoubleRoot Singular Section V
open MvPowerSeries (X C)
variable {K : Type u} [Field K] [CharZero K] (c : K)
attribute [local instance] p_prime

attribute [local instance] η_prime local_stalk

abbrev F := germ (idG K) c
abbrev transverseRing := completeAt (F c)
abbrev J : Ideal (transverseRing c) :=
  (m K).map (Ideal.Quotient.mk (Ideal.span {F c}))
abbrev completion := AdicCompletion (maximalIdeal (stalk c)) (stalk c)

theorem image_H : generic c (H c) = F c :=
  (generic_on c _).trans (equation_value c)

def evalAt : stalk c →+* transverseRing c :=
  (Jets.descend (image_H c)).comp (quotientIso c).symm.toRingHom

theorem evalAt_on (f : S K) :
    evalAt c (base c (q c f)) = Ideal.Quotient.mk _ (φ c f) := by
  rw [←quotientIso_on]
  change Jets.descend (image_H c)
    ((quotientIso c).symm (quotientIso c (Ideal.Quotient.mk (I c) (inclusion c f)))) = _
  rw [RingEquiv.symm_apply_apply,Jets.descend_mk,generic_on]

theorem jets : Jets.Recognizes (maximalIdeal (stalk c)) (J c) (evalAt c) :=
  Transport.recognize (quotientIso c) (ideal_quotient c)
    (Jets.quotients (recognizes c) (image_H c))

omit [CharZero K] in
theorem transverse_complete : IsAdicComplete (J c) (transverseRing c) :=
  quotient_complete (F c)

def over : Algebra (stalk c) (transverseRing c) := (evalAt c).toAlgebra
attribute [local instance] over transverse_complete

/-- The algebra structure on the target is induced specifically by evalAt. -/
def identified : completion c ≃ₐ[stalk c] transverseRing c :=
  Jets.Recognizes.equivalence (J := J c) (jets c)

theorem identified_on (f : S K) :
    identified c (algebraMap (stalk c) (completion c) (base c (q c f))) =
      Ideal.Quotient.mk _ (φ c f) :=
  ((identified c).commutes _).trans (evalAt_on c f)

#print axioms evalAt_on
#print axioms jets
#print axioms identified
#print axioms identified_on

end HigherReconstruction.D5Contact.Formal.Geometry.GenericChart

