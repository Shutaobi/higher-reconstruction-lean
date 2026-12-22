import HigherReconstruction.PeifferMatlis
import Mathlib.RingTheory.LocalRing.Basic

/-!
# The coinduced module Homₖ(R,k) and the explicit extension required by Baer
-/
noncomputable section
namespace HigherReconstruction.Matlis.Hull
open IsLocalRing
open scoped Classical
universe u
set_option maxRecDepth 3600
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 35000
variable {k R D : Type u} [Field k] [CommRing R] [Algebra k R] [AddCommGroup D] [Module R D]


variable (k R)
def action : Module R (R →ₗ[k] k) where
  smul r f := f.comp (LinearMap.mulLeft k r)
  one_smul f := LinearMap.ext fun x => congrArg f (one_mul x)
  mul_smul r s f := LinearMap.ext fun x =>
    congrArg f (show r*s*x=s*(r*x) by ac_rfl)
  smul_zero _ := LinearMap.ext fun _ => rfl
  smul_add _ _ _ := LinearMap.ext fun _ => rfl
  zero_smul f := LinearMap.ext fun x => by
    change f (0*x) = 0
    rw [zero_mul,map_zero]
  add_smul r s f := LinearMap.ext fun x => by
    change f ((r+s)*x) = f (r*x) + f (s*x)
    rw [add_mul,map_add]

attribute [local instance] action

theorem tower : IsScalarTower k R (R →ₗ[k] k) :=
  IsScalarTower.of_algebraMap_smul fun c f => LinearMap.ext fun x => by
    change f (algebraMap k R c * x) = c • (f x)
    rw [←Algebra.smul_def,map_smul]

attribute [local instance] tower

theorem coinduced : Module.Injective R (R →ₗ[k] k) := by
  apply Module.Baer.injective
  intro I g
  let h : I.restrictScalars k →ₗ[k] k :=
    { toFun := fun x => g x 1
      map_add' := fun x y => by rw [map_add];rfl
      map_smul' := fun r x => by
        change g (r • (x : I)) 1 = r • g x 1
        rw [g.map_smul_of_tower];rfl }
  obtain ⟨v,hv⟩ := LinearMap.exists_extend (p := I.restrictScalars k) h
  refine ⟨(LinearMap.id (M:=R) (R:=R)).smulRight v,fun x hx => LinearMap.ext fun y => ?_⟩
  have ey := LinearMap.congr_fun hv (y • (⟨x,hx⟩ : I))
  change v (y*x) = g (y • (⟨x,hx⟩ : I)) 1 at ey
  rw [map_smul] at ey
  change v (y*x) = g ⟨x,hx⟩ (y*1) at ey
  change v (x*y) = g ⟨x,hx⟩ y
  rwa [mul_comm y x,mul_one] at ey

#print axioms action
#print axioms tower
#print axioms coinduced

end HigherReconstruction.Matlis.Hull

