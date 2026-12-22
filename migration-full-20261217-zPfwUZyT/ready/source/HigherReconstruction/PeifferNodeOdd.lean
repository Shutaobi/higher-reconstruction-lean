import HigherReconstruction.PeifferNodeVanishing

/-! # The odd bimodule is the regular bimodule, not a vanishing coefficient -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open PowerSeries FixedPhi
universe u
variable {k M D : Type u} [Field k] [AddCommGroup M] [Module k M]
attribute [local instance] Series.isLocal Series.isNoetherian

variable {A R : Type u} [Ring A] [Algebra k A] [Ring R] [Algebra (O k) R]
  [Algebra k R] [IsScalarTower k (O k) R] {F : Parameter k A R}
  {P : Chart k R} {b : FixedPhi.Actions k k A M} (p : Chart.Duality F P b)
  (θ : A ≃ₐ[k] O k)

def reg : M ≃ₗ[k] A :=
  p.omega.trans ((any_read F θ).trans θ.symm.toLinearEquiv)

theorem reg_left (x : A) (m : M) :
    reg p θ (b.left x m) = x * reg p θ m := by
  change θ.symm (any_read F θ (p.omega (b.left x m))) = x * θ.symm (any_read F θ (p.omega m))
  rw [p.left, any_read_left, map_mul, θ.symm_apply_apply]

theorem reg_right (x : A) (m : M) :
    reg p θ (b.right m x) = reg p θ m * x := by
  change θ.symm (any_read F θ (p.omega (b.right m x))) = θ.symm (any_read F θ (p.omega m)) * x
  rw [p.right, any_read_right, map_mul, θ.symm_apply_apply]

include p θ in
theorem odd_nonzero : Nontrivial M :=
  by
    let e := (reg p θ).trans θ.toLinearEquiv
    exact ⟨e.symm 1, e.symm 0, e.symm.injective.ne one_ne_zero⟩

def regular (k : Type u) [Field k] : FixedPhi.Actions k k (O k) (O k) where
  L := LinearMap.mul k _
  R := LinearMap.mul k _
  L_one := one_mul
  R_one := mul_one
  L_mul := mul_assoc
  R_mul x a c := (mul_assoc x a c).symm
  LR x a c := (mul_assoc x a c).symm
  L_c r x a := mul_smul_comm r x a
  R_c r a x := smul_mul_assoc r a x

def regular_change : FixedPhi.Change b (regular k) θ where
  centre := RingEquiv.refl k
  coeff := {
    e := ((reg p θ).trans θ.toLinearEquiv).toAddEquiv
    left x m := by
      change θ (reg p θ (b.left x m)) = θ x * θ (reg p θ m)
      rw [reg_left, map_mul]
    right m x := by
      change θ (reg p θ (b.right m x)) = θ (reg p θ m) * θ x
      rw [reg_right, map_mul] }
  kcomm := map_smul ((reg p θ).trans θ.toLinearEquiv)
  ccomm := map_smul ((reg p θ).trans θ.toLinearEquiv)

theorem regular_vanishes : Subsingleton (regular k).HH3 :=
  vanishing _ (LinearEquiv.refl k (O k)) (fun _ _ => rfl)

include p θ in
theorem kernel_vanishes : Subsingleton b.HH3 := by
  letI := regular_vanishes (k:=k)
  exact (regular_change p θ).transportEquiv.injective.subsingleton

variable (F) in
include θ in
theorem cyclic_curve (x : F.actions.HH3) :
    FixedPhi.cyclic (Subring.center R) x = {0} := by
  letI := any_hh_zero F θ
  ext y
  constructor
  · exact fun _ => Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)
  · exact fun _ => ⟨0,Subsingleton.elim _ _⟩

#print axioms reg_left
#print axioms reg_right
#print axioms odd_nonzero
#print axioms regular_vanishes
#print axioms kernel_vanishes
#print axioms cyclic_curve
end HigherReconstruction.ResidueDual.Node
