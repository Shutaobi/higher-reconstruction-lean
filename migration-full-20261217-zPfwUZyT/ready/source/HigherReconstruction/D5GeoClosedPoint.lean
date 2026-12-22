import HigherReconstruction.D5GeoCompletion
import HigherReconstruction.D5QuotientLift

/-!
# The closed point is exactly the four-coordinate origin

In particular, the adic completion used above is at the closed point of
the affine target and not a completion along the t-axis.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Affine
open GenericDoubleRoot Weyl Singular
variable {K : Type*} [Field K]

open OrdinaryFamilyJet
variable [CharZero K] (c : K)

def residue : Local.BaseRing c →+* K :=
  Ideal.Quotient.lift _ MvPowerSeries.constantCoeff (by
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul,QuotientLift.H_c_constant_zero,zero_mul])

theorem residue_mk (u : S K) :
    residue c (Ideal.Quotient.mk _ u) = MvPowerSeries.constantCoeff u := rfl

theorem residue_max : maximal c = RingHom.ker (residue c) := by
  ext z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [RingHom.mem_ker,residue_mk]
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h
    have hh := congrArg (residue c) he
    rw [residue_mk,residue_mk] at hh
    exact hh.symm.trans (const_zero_in_ordinary hu)
  · intro h
    apply Ideal.mem_map_of_mem
    have hu := ordinary_order (f:=a) (n:=1) (by rw [Nat.cast_one]; exact order_one_le_of_const_zero a h)
    rwa [pow_one] at hu

theorem residue_closed : closed c = RingHom.ker ((residue c).comp (morphism c)) := by
  ext z
  have h := (recognized c).strict 1 z
  rw [pow_one,pow_one,algebra_map,residue_max,RingHom.mem_ker] at h
  exact h.symm

theorem residue_surjective : Function.Surjective ((residue c).comp (morphism c)) := by
  intro a
  refine ⟨Ideal.Quotient.mk _ (incl (MvPolynomial.C a)),?_⟩
  rw [RingHom.comp_apply,morphism_mk,residue_mk,embed_incl,lift_C,
    MvPowerSeries.constantCoeff_C]

theorem closed_maximal : (closed c).IsMaximal := by
  rw [residue_closed]
  exact RingHom.ker_isMaximal_of_surjective _ (residue_surjective c)

theorem germ_maximal : (maximal c).IsMaximal := by
  rw [residue_max]
  apply RingHom.ker_isMaximal_of_surjective
  exact fun a => ⟨Ideal.Quotient.mk _ (MvPowerSeries.C a),by rw [residue_mk,MvPowerSeries.constantCoeff_C]⟩

end Affine

end HigherReconstruction.D5Contact.Formal.Geometry
