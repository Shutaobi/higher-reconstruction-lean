import HigherReconstruction.PeifferNodePolarShape
import HigherReconstruction.HHBarCharHExtPolarFinite

/-! # Arbitrary four-coordinate Morse expression, no omitted axes chosen

Transport along the proved contact normalization, recover the original
residual rather than only its normalized image. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open MvPowerSeries IsLocalRing Characteristic.K.HExt.Polar
universe u
variable {k I U : Type u} [Field k] [CommRing U] [Algebra k U] [IsLocalRing U]

theorem target_residue {F : MvPowerSeries I k} (e : U ≃ₐ[k] TargetRing F) :
    Function.Surjective (algebraMap k (U ⧸ maximalIdeal U)) := by
  let π := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k (Ideal.span {F}))
  have surj : Function.Surjective π :=
    e.symm.surjective.comp (Ideal.Quotient.mkₐ_surjective k (Ideal.span {F}))
  intro y
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨G,rfl⟩ := surj r
  refine ⟨constantCoeff G,?_⟩
  change Ideal.Quotient.mk _ (algebraMap k U (constantCoeff G)) = _
  rw [←π.commutes,Ideal.Quotient.eq,←map_sub]
  change algebraMap k (MvPowerSeries I k) (constantCoeff G) - G ∈
    Ideal.comap π (maximalIdeal U)
  rw [eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ surj)]
  change ¬IsUnit (C (constantCoeff G) - G)
  rw [isUnit_iff_constantCoeff,map_sub,constantCoeff_C,sub_self]
  exact not_isUnit_zero

variable {J : Type u} [Fintype I] [DecidableEq I] [Fintype J] [CharZero k]
  (A : Split k I J)

def SplitProfile : Prop :=
  Fintype.card A.residual = 1 ∧ A.o.isSome = true ∧ Fintype.card J = 1 ∧ A.h = 0

theorem split_profile (h : Profile A.normalized) : SplitProfile A :=
  ⟨h.1,h.2.1,h.2.2.1,A.zero_iff.mpr h.2.2.2.1⟩

#print axioms target_residue
#print axioms split_profile
end HigherReconstruction.ResidueDual.Node.Chart

