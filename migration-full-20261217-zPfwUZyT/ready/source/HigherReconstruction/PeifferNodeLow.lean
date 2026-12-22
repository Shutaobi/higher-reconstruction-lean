import HigherReconstruction.PeifferNodeCoord

/-! # Finite order control of algebra operations on unrestricted formal series -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open PowerSeries
universe u
variable {k : Type u} [Field k]

def level (p : Poly) := p.1+(p.2.1+p.2.2)/2

def Below (n : ℕ) (x y : Triple k) := ∀ p : Poly, level p < n → coord p x = coord p y

namespace Below
variable {m n : ℕ} {x y z w : Triple k}

theorem mono (h : Below n x y) (hm : m ≤ n) : Below m x y :=
  fun p hp => h p (lt_of_lt_of_le hp hm)

theorem symm (h : Below n x y) : Below n y x :=
  fun p hp => (h p hp).symm

theorem trans (h : Below n x y) (g : Below n y z) : Below n x z :=
  fun p hp => (h p hp).trans (g p hp)

theorem add (h : Below n x y) (g : Below n z w) : Below n (x+z) (y+w) := by
  intro p hp
  rw [map_add,map_add,h p hp,g p hp]

theorem mul (h : Below n x y) (g : Below n z w) : Below n (x*z) (y*w) := by
  rintro ⟨l,a,b⟩ hp
  change l+(a+b)/2 < n at hp
  change coeff l (coeff b (coeff a (x*z))) = coeff l (coeff b (coeff a (y*w)))
  rw [coeff_mul,coeff_mul,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i.1+i.2=a := Finset.mem_antidiagonal.mp hi
  rw [coeff_mul,coeff_mul,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j.1+j.2=b := Finset.mem_antidiagonal.mp hj
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t.1+t.2=l := Finset.mem_antidiagonal.mp ht
  exact congrArg₂ (· * ·)
    (h (t.1,i.1,j.1) (by change t.1+(i.1+j.1)/2 < n;omega))
    (g (t.2,i.2,j.2) (by change t.2+(i.2+j.2)/2 < n;omega))

end Below

theorem coord_ext {x y : Triple k} (h : ∀ p : Poly, coord p x = coord p y) : x=y := by
  ext a b l : 3
  exact h (l,a,b)

theorem coord_neg (p : Poly) (x : Triple k) :
    coord p (negBoth k x) = (-1:k)^(p.2.1+p.2.2)*coord p x := by
  have sign {R : Type u} [CommRing R] (n : ℕ) :
      (-1:PowerSeries R)^n = C ((-1:R)^n) := by rw [map_pow,map_neg,map_one]
  change coeff p.1 (coeff p.2.2 (coeff p.2.1 (negBoth k x))) = _
  rw [neg_coeff,sign,coeff_C_mul,coeff_rescale,←mul_assoc,←pow_add,sign,coeff_C_mul]
  rfl

#print axioms Below.mul
#print axioms coord_neg
end HigherReconstruction.ResidueDual.Node.Cech

