import HigherReconstruction.PeifferNodeSplit
import HigherReconstruction.PeifferStableMap

/-! # The two skew operators on the actual direct sum R ⊕ M -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]

namespace Reflection
variable (r : Reflection k S)

variable [NeZero (2:k)]

def endAlgebra (k R M : Type u) [Field k] [CommRing R] [Algebra k R] [AddCommGroup M]
    [Module k M] [Module R M] [IsScalarTower k R M] :
    Algebra k (Module.End R (R × M)) := inferInstance

abbrev V := r.base × r.anti
abbrev E := Module.End r.base r.V

@[local instance] abbrev ownAlgebra : Algebra k r.E := endAlgebra k r.base r.anti

set_option maxHeartbeats 900000

def op (x : S) : r.E :=
  r.split.symm.toLinearMap.comp ((LinearMap.mul r.base S x).comp r.split.toLinearMap)

theorem op_apply (x : S) (p : r.V) : r.split (r.op x p) = x * r.split p :=
  r.split.apply_symm_apply _

def j : S →ₐ[k] r.E where
  toFun := r.op
  map_zero' := by
    apply LinearMap.ext
    intro p
    apply r.split.injective
    rw [r.op_apply,zero_mul,LinearMap.zero_apply,map_zero]
  map_one' := by
    apply LinearMap.ext
    intro p
    apply r.split.injective
    rw [r.op_apply,one_mul,Module.End.one_apply]
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro p
    apply r.split.injective
    rw [r.op_apply,add_mul,LinearMap.add_apply,map_add,r.op_apply,r.op_apply]
  map_mul' := by
    intro x y
    apply LinearMap.ext
    intro p
    apply r.split.injective
    rw [r.op_apply,Module.End.mul_apply,r.op_apply,r.op_apply,mul_assoc]
  commutes' := by
    intro c
    apply LinearMap.ext
    intro p
    apply r.split.injective
    rw [r.op_apply,Module.algebraMap_end_apply,← Algebra.smul_def]
    exact (map_smul (r.split.toLinearMap.restrictScalars k) c p).symm

theorem j_apply (x : S) (p : r.V) : r.split (r.j x p) = x * r.split p := r.op_apply x p

def invol : Module.End r.base S where
  toFun := r.σ
  map_add' := map_add _
  map_smul' := by
    intro c x
    change r.σ (c.val*x) = c.val * r.σ x
    rw [map_mul,r.fixed]

def z : r.E := r.split.symm.toLinearMap.comp (r.invol.comp r.split.toLinearMap)

theorem z_apply (p : r.V) : r.split (r.z p) = r.σ (r.split p) := r.split.apply_symm_apply _

theorem z_sq : r.z * r.z = 1 := by
  apply LinearMap.ext
  intro p
  apply r.split.injective
  rw [Module.End.mul_apply,r.z_apply,r.z_apply,r.involutive,Module.End.one_apply]

theorem z_twist (x : S) : r.z * r.j x = r.j (r.σ x) * r.z := by
  apply LinearMap.ext
  intro p
  apply r.split.injective
  rw [Module.End.mul_apply,Module.End.mul_apply,r.z_apply,r.j_apply,r.j_apply,
    r.z_apply,map_mul]

abbrev words := ((FiniteQuotient.Standard.C r.base r.anti).data k).words

theorem average : r.z + 1 = r.words.e + r.words.e := by
  apply LinearMap.ext
  intro p
  apply r.split.injective
  rw [LinearMap.add_apply,LinearMap.add_apply,Module.End.one_apply,map_add,map_add,r.z_apply,
    r.split_reflect,r.split_apply,r.split_apply]
  change p.1.val-p.2.val+(p.1.val+p.2.val)=(p.1.val+0)+(p.1.val+0)
  abel

#print axioms j
#print axioms z_twist
#print axioms average
end Reflection
end HigherReconstruction.ResidueDual.Node
