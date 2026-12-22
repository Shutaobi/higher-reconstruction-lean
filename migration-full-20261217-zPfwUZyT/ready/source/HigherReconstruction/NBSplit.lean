import HigherReconstruction.PeifferIsolatedSupport

/-!
# Elementary local splitting of a finite dual frame, without any local projective-free postulate
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open IsLocalRing ResidueDual.Series Standard
open scoped Classical
universe u

variable {D Y : Type u} [CommRing D] [AddCommGroup Y] [Module D Y]

def project (p : Y →ₗ[D] D) (w : Y) (e : p w = 1) : Y →ₗ[D] LinearMap.ker p :=
  (LinearMap.id - p.smulRight w).codRestrict (LinearMap.ker p) (by
    intro y
    change p (y - p y • w) = 0
    rw [map_sub,map_smul,e,smul_eq_mul,mul_one,sub_self])

theorem project_mem (p : Y →ₗ[D] D) (w : Y) (e : p w = 1) (z : LinearMap.ker p) :
    project p w e z.val = z := by
  apply Subtype.ext
  change z.val - p z.val • w = z.val
  rw [show p z.val = 0 from z.property,zero_smul,sub_zero]

def split (p : Y →ₗ[D] D) (w : Y) (e : p w = 1) : Y ≃ₗ[D] (D × LinearMap.ker p) where
  toFun y := (p y,project p w e y)
  invFun z := z.2.val + z.1 • w
  map_add' := by intro a b; simp only [map_add]; rfl
  map_smul' := by intro a b; simp only [map_smul,RingHom.id_apply]; rfl
  left_inv y := sub_add_cancel y (p y • w)
  right_inv := by
    rintro ⟨a,z⟩
    have h : p (z.val + a • w) = a := by
      rw [map_add,show p z.val = 0 from z.property,map_smul,e,smul_eq_mul,mul_one,zero_add]
    apply Prod.ext h
    apply Subtype.ext
    change z.val + a • w - p (z.val + a • w) • w = z.val
    rw [h,add_sub_cancel_right]

theorem project_kill (p : Y →ₗ[D] D) (v : Y) (a : D) (h : a * p v = 1) :
    project p (a • v) ((map_smul p _ _).trans h) v = 0 := by
  apply Subtype.ext
  change v - p v • a • v = 0
  rw [smul_comm (p v) a,←mul_smul,h,one_smul,sub_self]

#print axioms project_mem
#print axioms split
#print axioms project_kill
end HigherReconstruction.FiniteQuotient.Recognition
