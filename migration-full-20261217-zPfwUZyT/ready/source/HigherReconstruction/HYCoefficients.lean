import HigherReconstruction.HWComparison

/-!
# The coefficient field lives in the stalk itself; its image under the completion is standard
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

abbrev coefficientBase : Base K →+* stalk c :=
  ((base c).comp (q c)).comp axis.toRingHom

theorem coefficient_denominator (s : nonZeroDivisors (Base K)) :
    IsUnit (coefficientBase c s) := by
  have n : q c (axis (s:Base K)) ∉ η c := by
    change axis (s:Base K) ∉ (η c).comap (q c)
    rw [←inverse_image,p,RingHom.mem_ker,Section.on_axis]
    exact nonZeroDivisors.ne_zero s.property
  exact IsLocalization.map_units (stalk c) (⟨_,n⟩ : (η c).primeCompl)

def fraction : Generic K →+* stalk c := IsLocalization.lift (coefficient_denominator c)

theorem fraction_on (a : Base K) :
    fraction c (ι K a) = base c (q c (axis a)) :=
  IsLocalization.lift_eq (coefficient_denominator c) a

theorem eval_fraction : (evalAt c).comp (fraction c) = algebraMap (Generic K) (transverseRing c) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Base K))
  apply RingHom.ext
  intro a
  change evalAt c (fraction c (ι K a)) = _
  rw [fraction_on,evalAt_on,φ_axis]
  rfl

def laurent : Algebra (Generic K) (completion c) :=
  ((algebraMap (stalk c) (completion c)).comp (fraction c)).toAlgebra

attribute [local instance] laurent over

def marked : completion c ≃ₐ[Generic K] transverseRing c :=
  AlgEquiv.ofRingEquiv (f := (identified c).toRingEquiv) (by
    intro x
    change identified c (algebraMap (stalk c) (completion c) (fraction c x)) = _
    exact ((identified c).commutes _).trans (RingHom.congr_fun (eval_fraction c) x))

theorem marked_on (f : S K) :
    marked c (algebraMap (stalk c) (completion c) (base c (q c f))) =
      Ideal.Quotient.mk _ (φ c f) :=
  identified_on c f

#print axioms fraction_on
#print axioms eval_fraction
#print axioms marked
#print axioms marked_on

end HigherReconstruction.D5Contact.Formal.Geometry.GenericChart

