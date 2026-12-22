import HigherReconstruction.D5GeoArc

/-!
# The Cartan family agrees with both existing endpoints

This identifies the polynomial on the generic point and the full
four-variable complete equation, not just their initial forms.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl

variable {K : Type*} [Field K]

open Singular GenericDoubleRoot
open MvPowerSeries (X C)

def surfaceArc (c : K) : Vec (S K) := cartanArc C (X V.t) c
def genericArc (c : K) : Vec (Generic K) := fun i => algebraMap (Base K) (Generic K) (diskArc c i)

theorem generic_product (c : K) : orbitProduct (genericArc c) = genericP c := by
  rw [orbitProduct,Fin.prod_univ_five]
  exact rfl

theorem generic_polynomial (c : K) : familyF (genericArc c) = genericF c := by
  rw [familyF,Fin.prod_univ_five]
  simp only [genericArc,← map_pow]
  exact rfl

theorem generic_divX (c : K) : familyG (genericArc c) = genericG c := by
  rw [familyG,generic_polynomial,genericG]

variable [CharZero K]

theorem surface_product (c : K) : orbitProduct (surfaceArc c) = P_c c := by
  rw [orbitProduct,Fin.prod_univ_five,P_c,roots_core]
  simp only [orderedRoots,List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
  exact rfl

theorem surface_polynomial (c : K) (y : S K) :
    (familyF (surfaceArc c)).eval y = F_c c y := by
  rw [familyF,Fin.prod_univ_five,F_c,roots_core]
  simp only [orderedRoots,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    ← mul_assoc,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,pow_two]
  exact rfl

theorem surface_divX (c : K) :
    (familyG (surfaceArc c)).eval (X V.y) = G_c c (X V.y) := by
  apply X_mul_injective V.y
  change X V.y * _ = X V.y * _
  rw [family_eval,surface_polynomial,surface_polynomial,G_quotient]

theorem surface_H (c : K) :
    familyH (surfaceArc c) (X V.x) (X V.y) (X V.z) = H_c c := by
  rw [familyH,surface_product,surface_divX,H_c,map_ofNat]
  ring

end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
