import HigherReconstruction.HULaurent
import HigherReconstruction.D5GeoAffine
import HigherReconstruction.D5GeoTranslated

/-!
# Image of the exact hypersurface under the Laurent chart, without scalar extensions
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.GenericChart
open IsLocalRing Singular V Section Chart GenericDoubleRoot
open scoped Classical
open MvPowerSeries (X C coeff constantCoeff)
universe u
variable {K : Type u} [Field K] (c : K)
local notation "𝕋" => (X t : S K)
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 4800
set_option maxHeartbeats 1500000



open Weyl
abbrev idG (K : Type u) [Field K] := RingHom.id (Generic K)

theorem arc : φ c ∘ surfaceArc c = C ∘ genericArc c := by
  rw [← Weyl.on_axis]
  funext i
  exact φ_axis c _

theorem image_y : φ c (X y) = embed (Y (idG K) c) := by
  have h := φ_y c
  rw [←backward_y,backward,map_sub,φ_axis] at h
  rw [sub_eq_iff_eq_add.mp h,Y,map_add,embed_X,embed_C,add_comm]
  rfl

variable [CharZero K]

theorem shift_z : ι K (disp c z) = z₀ (idG K) c := by
  have h := section_yz_plus_p_zero c
  rw [map_add,map_mul,map_P_actual,singSection_X,singSection_X,singSection_X] at h
  have e := congrArg (ι K) h
  rw [map_add,map_mul,map_zero] at e
  have e₁ : ι K ((orderedRoots PowerSeries.C PowerSeries.X c).prod) = genericP c := by
    simp only [orderedRoots,List.prod_cons,List.prod_nil,mul_one,←mul_assoc,map_mul]
    rfl
  rw [z₀,eq_div_iff (center_ne (idG K) c),mul_comm]
  apply eq_neg_of_add_eq_zero_left
  rw [← show genericP c = idG K (genericP c) from rfl,← e₁]
  exact e

theorem image_z : φ c (X z) = X Axis.z + C (z₀ (idG K) c) := by
  have h := φ_z c
  rw [←backward_z,backward,map_sub,φ_axis,shift_z] at h
  exact sub_eq_iff_eq_add.mp h

omit [CharZero K] in
theorem coefficients_family (v : target K) :
    (familyG (C ∘ genericArc c)).eval v =
      (G (idG K) c).eval₂ C v := by
  rw [←map_G,Polynomial.eval_map,generic_divX,G,idG,Polynomial.map_id]

omit [CharZero K] in
theorem orbit : orbitProduct (C ∘ genericArc c : Vec (target K)) = C (genericP c) := by
  rw [←generic_product,orbitProduct,orbitProduct,map_prod]
  rfl

theorem equation_value : φ c (H_c c) = germ (idG K) c := by
  rw [←surface_H,map_H,arc,φ_x,image_y,image_z,familyH,coefficients_family,orbit]
  rfl

#print axioms shift_z
#print axioms equation_value

end HigherReconstruction.D5Contact.Formal.Geometry.GenericChart

