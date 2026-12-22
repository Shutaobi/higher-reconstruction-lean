import HigherReconstruction.PeifferJetMaps
import HigherReconstruction.PeifferJetBasis

/-! # Paired coordinates record both linear maps and no determinant conditions -/
noncomputable section
namespace HigherReconstruction.ContactDescent
universe u v w z
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

namespace Frame
variable {ι : Type} [Fintype ι] (b : Module.Basis ι k A)


abbrev Coord (ι : Type) := Bool × ι × ι
def side (g : group k A) (p : Bool) : A →ₗ[k] A :=
  if p then g.val.symm.toLinearMap else g.val.toLinearMap

def code (g : group k A) : Coord ι → k :=
  fun ⟨p,i,j⟩ => b.repr (side g p (b j)) i

def decode (z : Coord ι → k) (p : Bool) : A →ₗ[k] A :=
  b.constr k fun j => b.equivFun.symm fun i => z (p,i,j)

theorem decode_rep (z : Coord ι → k) (p : Bool) (i j : ι) :
    b.repr (decode b z p (b j)) i = z (p,i,j) := by
  rw [decode,Module.Basis.constr_basis]
  exact congrFun (b.equivFun.apply_symm_apply _) i

@[simp] theorem decode_code (g : group k A) (p : Bool) :
    decode b (code b g) p = side g p := by
  apply b.ext
  intro j
  apply b.repr.injective
  ext i
  exact decode_rep b _ p i j

theorem code_injective : Function.Injective (code b) := by
  intro g h e
  have ex := congrArg (fun z => decode b z false) e
  simp only [decode_code] at ex
  exact group_ext (fun x => DFunLike.congr_fun ex x)

theorem repr_lin {B : Type w} [AddCommGroup B] [Module k B]
    {η : Type} (c : Module.Basis η k B) (T : A →ₗ[k] B) (x : A) (i : η) :
    c.repr (T x) i = ∑ j, b.repr x j * c.repr (T (b j)) i := by
  conv => lhs; rw [← b.sum_repr x]
  simp only [map_sum,map_smul,Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul]

theorem repr_decode (z : Coord ι → k) (p : Bool) (x : A) (i : ι) :
    b.repr (decode b z p x) i = ∑ j, b.repr x j * z (p,i,j) := by
  rw [repr_lin b b]
  simp only [decode_rep]

theorem repr_mul (x y : A) (i : ι) :
    b.repr (x*y) i = ∑ j, ∑ l, b.repr x j * b.repr y l * b.repr (b j*b l) i := by
  conv => lhs; rw [← b.sum_repr x,← b.sum_repr y]
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum,Finsupp.finset_sum_apply,
    smul_mul_assoc,mul_smul_comm,map_smul,Finsupp.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))
  rw [← mul_assoc,mul_comm (b.repr y l)]

#print axioms code_injective
#print axioms repr_mul
end Frame
end HigherReconstruction.ContactDescent

