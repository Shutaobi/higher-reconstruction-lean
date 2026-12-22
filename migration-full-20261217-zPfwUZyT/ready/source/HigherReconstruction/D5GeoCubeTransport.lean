import HigherReconstruction.D5GeoCubeBalanced

/-! The K-algebra isomorphism on actual generic fibres and its induced
K-linear isomorphism on the principal-parts quotients. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
open ResidueDual ResidueDual.Parameter
open scoped TensorProduct
universe u
variable {K R S : Type u} [Field K] [Ring R] [Ring S] [Algebra (O K) R] [Algebra (O K) S]

namespace Cube
open PowerSeries

variable [Algebra K R] [Algebra K S]
  {φ : R ≃ₐ[K] S}

variable [IsScalarTower K (O K) R] [IsScalarTower K (O K) S]

theorem part_smul (n : ℕ) (c : K) (a : R) :
    part (K:=K) n (c • a) = c • part (K:=K) n a :=
  map_smul ((part n).restrictScalars K) c a

theorem push_smul (h : Fixes φ) (c : K) (z : Localized K R) :
    push h (c • z) = c • push h z := by
  obtain ⟨n,a,rfl⟩ := part_rep z
  rw [← part_smul,push_part,map_smul,part_smul,push_part]

omit [IsScalarTower K (O K) R] [IsScalarTower K (O K) S] in
theorem push_one (h : Fixes φ) : push h 1 = 1 := by
  change push h (lattice (k:=K) 1) = lattice (k:=K) 1
  rw [push_lattice,map_one]

def generic (h : Fixes φ) : Localized K R ≃ₐ[K] Localized K S where
  __ := push h
  map_mul' := push_mul h
  commutes' c := by
    change push h _ = _
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,push_smul,push_one]
  invFun := push h.inverse
  left_inv := push_inverse h
  right_inv := push_inverse h.inverse

theorem generic_lattice (h : Fixes φ) (a : R) :
    generic h (lattice (k:=K) a) = lattice (k:=K) (φ a) :=
  push_lattice h a

def descend (h : Fixes φ) : Principal K R →ₗ[K] Principal K S :=
  ((LinearMap.range (lattice (k:=K) (B:=R))).restrictScalars K).liftQ
    (((principal (k:=K)).restrictScalars K).comp (generic h).toLinearMap) (by
      rintro _ ⟨a,rfl⟩
      change principal (k:=K) (generic h (lattice (k:=K) a)) = 0
      rw [generic_lattice,principal_zero_lattice])

theorem descend_apply (h : Fixes φ) (z : Localized K R) :
    descend h (principal (k:=K) z) = principal (k:=K) (generic h z) := rfl

theorem descend_inv (h : Fixes φ) (p : Principal K R) :
    descend h.inverse (descend h p) = p := by
  obtain ⟨z,rfl⟩ := principal_surj p
  rw [descend_apply,descend_apply]
  exact congrArg (principal (k:=K)) (push_inverse h z)

def bar (h : Fixes φ) : Principal K R ≃ₗ[K] Principal K S where
  __ := descend h
  invFun := descend h.inverse
  left_inv := descend_inv h
  right_inv := descend_inv h.inverse

theorem bar_slot (h : Fixes φ) (n : ℕ) (a : R) :
    bar h (slot (k:=K) (3*n) a) = slot (k:=K) (3*n) (φ a) :=
  congrArg (principal (k:=K)) (push_part h n a)

theorem bar_natural (h : Fixes φ) (f : R →ₗ[O K] R) (g : S →ₗ[O K] S)
    (hf : ∀ a, φ (f a) = g (φ a)) (z : Principal K R) :
    bar h (onPrincipal f z) = onPrincipal g (bar h z) := by
  obtain ⟨w,rfl⟩ := principal_surj z
  obtain ⟨n,a,rfl⟩ := part_rep w
  change bar h (onPrincipal f (slot (k:=K) (3*n) a)) =
    onPrincipal g (bar h (slot (k:=K) (3*n) a))
  rw [slot_apply,bar_slot,bar_slot,slot_apply,hf]

theorem bar_left (h : Fixes φ) (a : R) (z : Principal K R) :
    bar h (onPrincipal (LinearMap.mulLeft (O K) a) z) =
      onPrincipal (LinearMap.mulLeft (O K) (φ a)) (bar h z) :=
  bar_natural h _ _ (map_mul φ a) z

theorem bar_right (h : Fixes φ) (a : R) (z : Principal K R) :
    bar h (onPrincipal (LinearMap.mulRight (O K) a) z) =
      onPrincipal (LinearMap.mulRight (O K) (φ a)) (bar h z) :=
  bar_natural h _ _ (fun b => map_mul φ b a) z

end Cube

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
