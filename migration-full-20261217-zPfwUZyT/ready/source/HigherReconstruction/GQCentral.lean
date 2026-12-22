import HigherReconstruction.GQChart
import HigherReconstruction.D5GeoFunctorial
import HigherReconstruction.D5GeoDetermined

/-!
# The literal D₅ potential on the special fibre is x² + u z² + u⁴
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open Singular Chart
open MvPowerSeries (X C HasSubst substAlgHom)
universe u
variable {K : Type u} [Field K]
local notation "𝕋" => (X V.t : S K)
local notation "𝕏" => (X V.x : S K)
local notation "𝕐" => (X V.y : S K)
local notation "ℤz" => (X V.z : S K)
local notation "χ" => (X Axis.x : Ring3 K)
local notation "υ" => (X Axis.u : Ring3 K)
local notation "ζ" => (X Axis.z : Ring3 K)
set_option maxHeartbeats 300000



open Weyl

theorem zero_parameters (c : K) :
    (eval0 : S K →ₐ[K] Ring3 K).toRingHom ∘ surfaceArc c = 0 := by
  rw [surfaceArc,map_arc]
  change cartanArc _ (eval0 𝕋) c = 0
  rw [at_t]
  funext i
  fin_cases i <;> simp [cartanArc,b1,b2,b3,b4,b5,rootCore]

theorem fifth {A : Type u} [CommRing A] :
    familyF (0 : Vec A) = Polynomial.X^5 := by
  rw [familyF,Fin.prod_univ_five]
  simp [pow_succ,mul_assoc]

theorem special_H : familyH (0 : Vec (Ring3 K)) χ υ ζ = Surface.surf := by
  rw [familyH,familyG,fifth,Polynomial.divX_X_pow,orbitProduct,Fin.prod_univ_five]
  simp [Surface.surf]

theorem specialise [CharZero K] (c : K) : (actual K).φ (H_c c) = Surface.surf := by
  rw [← surface_H]
  change (eval0 : S K →ₐ[K] Ring3 K).toRingHom (familyH _ _ _ _) = _
  rw [map_H,zero_parameters]
  change familyH (0 : Vec (Ring3 K)) (eval0 𝕏) (eval0 𝕐) (eval0 ℤz) = _
  rw [eval0,Surface.cut_X,Surface.cut_X,Surface.cut_X]
  exact special_H

theorem regular [CharZero K] (c : K) : Function.Injective ((actual K).φ (H_c c) * ·) := by
  rw [specialise]
  letI : IsDomain (Ring3 K) := NoZeroDivisors.to_isDomain _
  exact fun _ _ e => mul_left_cancel₀ Surface.surface_nonzero e

#print axioms regular
#print axioms zero_parameters
#print axioms specialise
#print axioms Surface.surface_nonzero

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

