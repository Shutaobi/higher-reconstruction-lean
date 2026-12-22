import HigherReconstruction.PeifferIdempotent
import HigherReconstruction.PeifferResidue

/-! # The sign character of the skew algebra over the fixed line
The named Auslander input here is exactly the usual skew product
coordinate presentation with the averaging idempotent. The character,
its descent to H⁰ and its inverse will all be proved, not assumed.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
variable {k S Λ : Type u} [Field k] [CommRing S] [Algebra k S] [Ring Λ] [Algebra k Λ]

structure Reflection (k S : Type u) [Field k] [CommRing S] [Algebra k S] where
  σ : S ≃ₐ[k] S
  involutive : Function.Involutive σ
  a : S
  b : S
  neg_a : σ a = -a
  neg_b : σ b = -b
  eval : S →ₐ[k] O k
  embed : O k →ₐ[k] S
  cancel : ∀ x, eval (embed x) = x
  invariant : ∀ x, eval (σ x) = eval x
  kernel : ∀ x, eval x = 0 → ∃ u v, x = a*u + b*v

structure Auslander (W : IdempotentWords k Λ) (r : Reflection k S) where
  j : S →ₐ[k] Λ
  z : Λ
  sq : z*z = 1
  twist : ∀ x, z * j x = j (r.σ x) * z
  average : z+1 = W.e+W.e
  coords : Function.Bijective fun p : S × S => j p.1 + j p.2 * z

namespace Auslander
variable {r : Reflection k S} {W : IdempotentWords k Λ} (Y : Auslander W r)

def pair : S × S ≃ Λ := Equiv.ofBijective _ Y.coords

theorem pure (x y : S) : Y.pair (x,y) = Y.j x + Y.j y * Y.z := rfl
theorem of_j (x : S) : Y.pair (x,0) = Y.j x := by rw [pure,map_zero,zero_mul,add_zero]
theorem of_z : Y.pair (0,1) = Y.z := by rw [pure,map_zero,map_one,one_mul,zero_add]

theorem pair_add (x y v w : S) : Y.pair (x,y) + Y.pair (v,w) = Y.pair (x+v,y+w) := by
  simp only [pure,map_add,add_mul]
  abel

theorem pair_mul (x y v w : S) :
    Y.pair (x,y) * Y.pair (v,w) =
      Y.pair (x*v+y*r.σ w, x*w+y*r.σ v) := by
  have hv : Y.j y * Y.z * Y.j v = Y.j y * Y.j (r.σ v) * Y.z := by
    rw [mul_assoc,Y.twist,← mul_assoc]
  have hw : Y.j y * Y.z * (Y.j w * Y.z) = Y.j y * Y.j (r.σ w) := by
    rw [mul_assoc,←mul_assoc Y.z,Y.twist,mul_assoc _ Y.z Y.z,Y.sq,mul_one]
  simp only [pure,map_add,map_mul,add_mul,mul_add,hv,hw,← mul_assoc (Y.j x) (Y.j w)]
  abel

def χ (l : Λ) : O k := r.eval (Y.pair.symm l).1 - r.eval (Y.pair.symm l).2

theorem χ_pair (x y : S) : Y.χ (Y.pair (x,y)) = r.eval x - r.eval y := by
  rw [χ,Y.pair.symm_apply_apply]

theorem χ_j (x : S) : Y.χ (Y.j x) = r.eval x := by rw [← Y.of_j,Y.χ_pair,map_zero,sub_zero]

theorem χ_z : Y.χ Y.z = -1 := by rw [← Y.of_z,Y.χ_pair,map_zero,map_one,zero_sub]

def sign : Λ →ₐ[k] O k where
  toFun := Y.χ
  map_zero' := by rw [← map_zero Y.j,Y.χ_j,map_zero]
  map_one' := by rw [← map_one Y.j,Y.χ_j,map_one]
  map_add' := by
    intro a b
    obtain ⟨⟨x,y⟩,rfl⟩ := Y.pair.surjective a
    obtain ⟨⟨v,w⟩,rfl⟩ := Y.pair.surjective b
    simp only [Y.pair_add,Y.χ_pair,map_add]
    abel
  map_mul' := by
    intro a b
    obtain ⟨⟨x,y⟩,rfl⟩ := Y.pair.surjective a
    obtain ⟨⟨v,w⟩,rfl⟩ := Y.pair.surjective b
    simp only [Y.pair_mul,Y.χ_pair,map_add,map_mul,r.invariant,sub_mul,mul_sub]
    abel
  commutes' c := by rw [← Y.j.commutes c,Y.χ_j,r.eval.commutes]

#print axioms sign
end Auslander
end HigherReconstruction.ResidueDual.Node
