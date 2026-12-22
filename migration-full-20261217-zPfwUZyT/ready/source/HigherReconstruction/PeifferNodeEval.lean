import HigherReconstruction.PeifferNodeCharts
import HigherReconstruction.PeifferNodeLinear

/-! # Evaluation on the formal neighbourhood respecting the reflection -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]
  (r : Reflection k S) (s : r.base)

def value : Multiplicative Poly →* S where
  toFun p := s.val ^ p.toAdd.1 * (r.a ^ p.toAdd.2.1 * r.b ^ p.toAdd.2.2)
  map_one' := by change s.val^0 * (r.a^0 * r.b^0)=1;simp
  map_mul' p q := by
    have e : (p*q).toAdd = p.toAdd + q.toAdd := rfl
    simp only [e,Prod.fst_add,Prod.snd_add,pow_add]
    ac_rfl

def ev : (Poly →₀ k) →ₗ[k] S := (AddMonoidAlgebra.lift k Poly S (value r s)).toLinearMap

theorem ev_single (p : Poly) (c : k) : ev r s (Finsupp.single p c) =
    c • (s.val^p.1 * (r.a^p.2.1 * r.b^p.2.2)) :=
  AddMonoidAlgebra.lift_single (value r s) p c

def atLine (j : ℤ) := (ev r s).comp (forward k j)

theorem at_single (j : ℤ) (p : Weight) (c : k) :
    atLine r s j (Finsupp.single p c) =
      c • (s.val^p.1 * (r.a^(2*(p.2.1:ℤ)+j-p.2.2).toNat * r.b^p.2.2.toNat)) := by
  rw [atLine,LinearMap.comp_apply,forward_single,ev_single]
  rfl

theorem at_mul {j : ℤ} {x y : Overlap k} (hx : x ∈ Common k 0) (hy : y ∈ Common k j) :
    atLine r s j (mul k x y) = atLine r s 0 x * atLine r s j y := by
  rw [atLine,LinearMap.comp_apply,forward_mul k hx hy]
  let a : AddMonoidAlgebra k Poly := forward k 0 x
  let b : AddMonoidAlgebra k Poly := forward k j y
  exact map_mul (AddMonoidAlgebra.lift k Poly S (value r s)) a b

theorem reflected {j : ℕ} (p : Poly) (hp : p ∈ eligible j) (c : k) :
    r.σ (ev r s (Finsupp.single p c)) = (-1:S)^j * ev r s (Finsupp.single p c) := by
  obtain ⟨n,h⟩ := hp
  have e : p.2.1+p.2.2 = 2*n+j := by omega
  rw [ev_single,map_smul,map_mul,map_pow,r.fixed,map_mul,map_pow,map_pow,r.neg_a,r.neg_b,
    neg_eq_neg_one_mul r.a,neg_eq_neg_one_mul r.b,mul_pow,mul_pow,mul_smul_comm]
  have hh : (-1:S)^p.2.1 * (-1:S)^p.2.2 = (-1:S)^j := by
    rw [←pow_add,e,pow_add,pow_mul,neg_sq,one_pow,one_pow,one_mul]
  rw [←hh]
  congr 1
  rw [mul_mul_mul_comm ((-1:S)^p.2.1),mul_left_comm]

theorem at_sign {j : ℕ} {x : Overlap k} (hx : x ∈ Common k j) :
    r.σ (atLine r s j x) = (-1:S)^j * atLine r s j x := by
  rw [atLine,LinearMap.comp_apply,forward_sum,map_sum,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ h => reflected r s _ (on_both ((Finsupp.mem_supported k _).mp hx h)) _

#print axioms at_mul
#print axioms at_sign
end HigherReconstruction.ResidueDual.Node.Cech

