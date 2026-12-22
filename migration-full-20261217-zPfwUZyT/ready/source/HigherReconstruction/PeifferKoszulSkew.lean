import HigherReconstruction.PeifferNodeExactDimension

/-! # Explicit right action from a semilinear involution
No reflection commutativity on the skew algebra is assumed. Since the
resolution consists of right modules, the pair decomposition is that
of the opposite ring. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient MulOpposite
universe u
variable {k S Λ F : Type u} [Field k] [CommRing S] [Algebra k S]
  [Ring Λ] [Algebra k Λ] {r : Reflection k S} {W : IdempotentWords k Λ}
  [AddCommGroup F] [Module k F] [Module S F]

structure Semi (r : Reflection k S) (F : Type u) [AddCommGroup F] [Module k F] [Module S F] where
  τ : F →ₗ[k] F
  sq : Function.Involutive τ
  twist : ∀ a x, τ (a • x) = r.σ a • τ x

namespace Auslander
variable (Y : Auslander W r) (t : Semi r F)

def opPair : S × S ≃ Λᵐᵒᵖ := Equiv.ofBijective _ Y.coords_op

theorem coeff_twist (a : S) : op Y.z * Y.coefficients a = Y.coefficients (r.σ a) * op Y.z := by
  change op Y.z * op (Y.j a) = op (Y.j (r.σ a)) * op Y.z
  rw [←op_mul,←op_mul,Y.twist,r.involutive]

theorem opAdd (x y u v : S) : Y.opPair (x,y)+Y.opPair (u,v)=Y.opPair (x+u,y+v) := by
  change Y.coefficients x + Y.coefficients y * op Y.z +
    (Y.coefficients u + Y.coefficients v * op Y.z) =
    Y.coefficients (x+u) + Y.coefficients (y+v) * op Y.z
  rw [map_add,map_add,add_mul,add_add_add_comm (Y.coefficients x)]

theorem opMul (x y u v : S) :
    Y.opPair (x,y)*Y.opPair (u,v)=Y.opPair (x*u+y*r.σ v,x*v+y*r.σ u) := by
  change (Y.coefficients x + Y.coefficients y * op Y.z) *
    (Y.coefficients u + Y.coefficients v * op Y.z) =
    Y.coefficients (x*u+y*r.σ v) + Y.coefficients (x*v+y*r.σ u) * op Y.z
  have h : op Y.z * op Y.z = 1 := by rw [←op_mul,Y.sq,op_one]
  rw [add_mul,mul_add,mul_add,mul_assoc (Y.coefficients y),Y.coeff_twist,
    mul_assoc (Y.coefficients y),←mul_assoc (op Y.z),Y.coeff_twist,
    mul_assoc _ (op Y.z),h,mul_one]
  simp only [map_add,map_mul,add_mul,mul_assoc]
  abel

def acting (b : Λᵐᵒᵖ) (x : F) := (Y.opPair.symm b).1 • x + (Y.opPair.symm b).2 • t.τ x

theorem acting_pair (a b : S) (x : F) :
    Y.acting t (Y.opPair (a,b)) x = a • x + b • t.τ x := by
  rw [acting,Y.opPair.symm_apply_apply]

theorem acting_coeff (a : S) (x : F) : Y.acting t (Y.coefficients a) x = a • x := by
  have e : Y.opPair (a,0) = Y.coefficients a := by
    change Y.coefficients a + Y.coefficients 0 * op Y.z = _
    rw [map_zero,zero_mul,add_zero]
  rw [←e,acting_pair,zero_smul,add_zero]

theorem acting_z (x : F) : Y.acting t (op Y.z) x = t.τ x := by
  have e : Y.opPair (0,1) = op Y.z := by
    change Y.coefficients 0 + Y.coefficients 1 * op Y.z = _
    rw [map_zero,map_one,one_mul,zero_add]
  rw [←e,acting_pair,zero_smul,one_smul,zero_add]

def skewAction : Module Λᵐᵒᵖ F where
  smul := Y.acting t
  add_smul b c x := by
    change Y.acting t (b+c) x = Y.acting t b x+Y.acting t c x
    obtain ⟨⟨a,d⟩,rfl⟩ := Y.opPair.surjective b
    obtain ⟨⟨u,v⟩,rfl⟩ := Y.opPair.surjective c
    rw [opAdd,acting_pair,acting_pair,acting_pair,add_smul,add_smul,add_add_add_comm]
  zero_smul x := by change Y.acting t 0 x = 0; rw [←map_zero Y.coefficients,acting_coeff,zero_smul]
  smul_add b x y := by change Y.acting t b (x+y) = Y.acting t b x + Y.acting t b y; simp only [acting,smul_add,map_add];abel
  smul_zero b := by change Y.acting t b 0 = 0; simp [acting]
  one_smul x := by change Y.acting t 1 x = x; rw [←map_one Y.coefficients,acting_coeff,one_smul]
  mul_smul b c x := by
    change Y.acting t (b*c) x = Y.acting t b (Y.acting t c x)
    obtain ⟨⟨a,d⟩,rfl⟩ := Y.opPair.surjective b
    obtain ⟨⟨u,v⟩,rfl⟩ := Y.opPair.surjective c
    rw [opMul,acting_pair,acting_pair,acting_pair]
    simp only [map_add,t.twist,t.sq x,smul_add,add_smul,mul_smul]
    abel

#print axioms skewAction
end Auslander
end HigherReconstruction.ResidueDual.Node
