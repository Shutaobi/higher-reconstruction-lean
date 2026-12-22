import HigherReconstruction.OddRoofSpinRaw
import HigherReconstruction.OddRoofPolyJacobiAll
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

namespace Sym
open Equiv
variable {n : ℕ} {i j u₀ v₀ : Fin n} {π : Equiv.Perm (Fin n)}
  {d : Fin n → ℤ} {X : Fin n → Key I} {R : Table P}


namespace Power
variable {A V : Type} [AddCommGroup V] [Module k V]

namespace Slice
variable {a b : ℕ}

namespace Bar
namespace Square

theorem phase₁ (k : Type) [Field k] (a b : ℤ) :
    Weight.χ k (a+b-1) * Weight.χ k (a-1) = Weight.χ k b := by
  rw [← Weight.sign_sum]
  apply Weight.sign_congr
  omega

theorem phase₂ (k : Type) [Field k] (a b c : ℤ) :
    Weight.χ k ((b-1)*(c-1)) * (Weight.χ k ((a+c-1)*(b-1)) *
      (Weight.χ k (b-1) * Weight.χ k (a-1))) =
    Weight.χ k b * Weight.eps k a b := by
  change _ = Weight.χ k b * Weight.χ k (a*b)
  simp only [← Weight.sign_sum]
  apply Weight.sign_congr
  rw [show (b-1)*(c-1)+((a+c-1)*(b-1)+(b-1+(a-1))) =
      b + a*b + 2*(b*c-b-c) by ring]
  omega

theorem phase₃ (k : Type) [Field k] (a b c : ℤ) :
    (Weight.χ k ((a-1)*(b-1)) * Weight.χ k ((a-1)*(c-1))) *
      (Weight.χ k ((b+c-1)*(a-1)) * (Weight.χ k (a-1) * Weight.χ k (b-1))) =
    -Weight.χ k b := by
  rw [← Weight.sign_step]
  simp only [← Weight.sign_sum]
  apply Weight.sign_congr
  rw [show (a-1)*(b-1)+(a-1)*(c-1)+((b+c-1)*(a-1)+(a-1+(b-1))) =
      b+1 + 2*(a*b+a*c-a-b-c) by ring]
  omega

theorem cyclic (o : Weight.Labels I) (a b c : ℤ) (x y z : LP k I)
    (hx : Weight.Grade a x) (hy : Weight.Grade b y) (hz : Weight.Grade c z) :
    Norm.poly k o (a+b) c (Norm.poly k o a b x y) z +
      Weight.χ k ((b-1)*(c-1)) •
        Norm.poly k o (a+c) b (Norm.poly k o a c x z) y +
      (Weight.χ k ((a-1)*(b-1)) * Weight.χ k ((a-1)*(c-1))) •
        Norm.poly k o (b+c) a (Norm.poly k o b c y z) x = 0 := by
  rw [Norm.poly_symmetric k o (a+c) b, Norm.poly_symmetric k o (b+c) a]
  simp only [Norm.poly,Norm.shifted,LinearMap.smul_apply,map_smul,smul_smul]
  rw [mul_comm (Weight.χ k (a-1)) (Weight.χ k (a+b-1)),phase₁,
    mul_comm (Weight.χ k (a-1)) (Weight.χ k (b-1)),phase₂,
    mul_comm (Weight.χ k (b-1)) (Weight.χ k (a-1)),phase₃,
    Weight.negPoly,mul_smul (Weight.χ k b) (Weight.eps k a b) (Weight.br o b (a+c) y (Weight.br o a c x z)),← smul_add,← Weight.jacobi o hx hy hz,
    add_neg_cancel]

omit [Fintype I] in
theorem atom_grade (k : Type) [Field k] (i : Key I) :
    Weight.Grade (deg i) (Cut.keyAtom i (1:k)) :=
  (Weight.mem_space.mp (Cut.keyAtom_mem (W:=2) i (1:k) rfl le_rfl)).1

def inner (k : Type) [Field k] (o : Weight.Labels I) (i j l : Key I) : LP k I :=
  Norm.poly k o (deg i+deg j) (deg l) (pair o k i j) (Cut.keyAtom l (1:k))

theorem triple (k : Type) [Field k] (o : Weight.Labels I) (i j l : Key I) :
    inner k o i j l +
      Weight.χ k ((deg j-1)*(deg l-1)) • inner k o i l j +
      (Weight.χ k ((deg i-1)*(deg j-1)) * Weight.χ k ((deg i-1)*(deg l-1))) •
        inner k o j l i = 0 :=
  cyclic o _ _ _ _ _ _ (atom_grade k i) (atom_grade k j) (atom_grade k l)

#print axioms phase₁
#print axioms phase₂
#print axioms phase₃
#print axioms cyclic
#print axioms atom_grade
#print axioms triple
end Square
end Bar
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
