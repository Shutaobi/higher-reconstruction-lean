import HigherReconstruction.HUBase
import HigherReconstruction.D5GeoClosedPoint

/-!
# The coefficient field enters both the IW input and the bar comparison via this exact residue map
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Local
open IsLocalRing Singular V Section Height
open MvPowerSeries (X C)
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)
local notation "𝕋" => (X t : S K)
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 4800
set_option maxHeartbeats 1500000



open ResidueDual.Node.Sing Moment.Transfer GenericDoubleRoot
attribute [local instance] local_ring




theorem field_at_origin :
    Function.Surjective (algebraMap K (BaseRing c ⧸ maximalIdeal (BaseRing c))) := by
  intro u
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨Affine.residue c x,?_⟩
  change Ideal.Quotient.mk _ (algebraMap K (BaseRing c) (Affine.residue c x)) =
    Ideal.Quotient.mk _ x
  apply Ideal.Quotient.eq.mpr
  rw [←eq_maximalIdeal (Affine.germ_maximal c),Affine.residue_max,RingHom.mem_ker,map_sub]
  change MvPowerSeries.constantCoeff (C (Affine.residue c x) : S K) - Affine.residue c x = 0
  rw [MvPowerSeries.constantCoeff_C,sub_self]

#print axioms field_at_origin

end HigherReconstruction.D5Contact.Formal.Geometry.Local

