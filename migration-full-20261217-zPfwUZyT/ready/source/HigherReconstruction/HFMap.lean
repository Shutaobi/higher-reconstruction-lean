import HigherReconstruction.HFControl

/-!
# The new projector after specializing the two-generated ideal
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
open FiniteQuotient FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open IsLocalRing
universe u
variable {R M N A B : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
set_option maxHeartbeats 1700000



namespace TestIdeal
open Cech.Time
variable {x y t : R}

theorem projector (h : Weak R [y,x,t]) :
    ∃ p : I t x →ₗ[R] Mod t (I t x),
      p (X t x) = reduce t _ (X t x) ∧ p (T t x) = 0 := by
  choose b c e using fun z : I t x => (factors _).mp z.property
  let v := reduce t _ (X t x)
  let β (z : I t x) := c z • v
  have eq (z : I t x) (a d : R) (w : t*a+x*d=z.val) : β z = d • v := by
    have hd : t * (a - b z) = x * (c z - d) := by
      rw [mul_sub,mul_sub,sub_eq_sub_iff_add_eq_add,add_comm (x*c z)]
      exact w.trans (e z).symm
    change c z • v = d • v
    rw [←sub_eq_zero,←sub_smul,show v = reduce t _ (X t x) from rfl,←map_smul]
    exact multiples_of_X h _ _ hd
  let p : I t x →ₗ[R] Mod t (I t x) := {
    toFun := β
    map_add' := by
      intro z w
      rw [eq (z+w) (b z+b w) (c z+c w) (by
        rw [mul_add,mul_add,add_add_add_comm,e,e];rfl),add_smul]
    map_smul' := by
      intro r z
      rw [eq (r • z) (r*b z) (r*c z) (by
        rw [mul_left_comm t r,mul_left_comm x r,←mul_add,e];rfl),mul_smul]
      rfl }
  refine ⟨p,?_,?_⟩
  · change β (X t x) = v
    rw [eq (X t x) 0 1 (by simp [X]),one_smul]
  · change β (T t x) = 0
    rw [eq (T t x) 1 0 (by simp [T]),zero_smul]

theorem genuine (h : Weak R [y,x,t]) :
    ∃ p : Module.End R (Mod t (I t x)),
      p (reduce t _ (X t x)) = reduce t _ (X t x) ∧
      p (reduce t _ (T t x)) = 0 := by
  obtain ⟨p,hx,ht⟩ := projector h
  refine ⟨(multiples t _).liftQ p ?_,hx,ht⟩
  intro z hz
  obtain ⟨a,ha⟩ := hz
  change t • a = z at ha
  rw [LinearMap.mem_ker,←ha,map_smul]
  exact (principal t (I t x)).time _

#print axioms projector
#print axioms genuine
end TestIdeal

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift

