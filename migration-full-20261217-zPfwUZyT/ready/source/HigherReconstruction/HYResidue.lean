import HigherReconstruction.HYCoefficients

/-!
# The residue field at the generic stalk is the chosen Laurent coefficient field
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

theorem away (s : (η c).primeCompl) :
    IsUnit (((ι K).comp (Local.readSection c)) s) := by
  rw [RingHom.comp_apply,isUnit_iff_ne_zero,map_ne_zero_iff _ inject_ι]
  exact s.property

def residue : stalk c →+* Generic K := IsLocalization.lift (away c)

theorem residue_on (a : Local.BaseRing c) :
    residue c (base c a) = ι K (Local.readSection c a) :=
  IsLocalization.lift_eq (away c) a

theorem residue_fraction : (residue c).comp (fraction c) = RingHom.id (Generic K) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Base K))
  apply RingHom.ext
  intro a
  change residue c (fraction c (ι K a)) = ι K a
  rw [fraction_on,residue_on]
  exact congrArg (ι K) (Section.on_axis c a)

theorem residue_surj : Function.Surjective (residue c) :=
  fun a => ⟨fraction c a,RingHom.congr_fun (residue_fraction c) a⟩

theorem residue_ker : RingHom.ker (residue c) = maximalIdeal (stalk c) := by
  ext x
  obtain ⟨s,a,e⟩ := represent (η c) x
  have u : IsUnit (base c s) := IsLocalization.map_units (stalk c) s
  rw [←cancel_unit _ u,←cancel_unit (maximalIdeal (stalk c)) u,e,RingHom.mem_ker]
  change residue c (base c a) = 0 ↔ into (η c) a ∈ maximalIdeal (loc (η c))
  rw [residue_on,map_eq_zero_iff _ inject_ι,contracted]
  rfl

def fibre : (stalk c ⧸ maximalIdeal (stalk c)) ≃+* Generic K :=
  (Ideal.quotEquivOfEq (residue_ker c).symm).trans
    (RingHom.quotientKerEquivOfSurjective (residue_surj c))

theorem fibre_on (a : Generic K) :
    fibre c (Ideal.Quotient.mk _ (fraction c a)) = a :=
  RingHom.congr_fun (residue_fraction c) a

#print axioms fibre
#print axioms fibre_on

end HigherReconstruction.D5Contact.Formal.Geometry.GenericChart

