import HigherReconstruction.OddRoofSpinRaw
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


/- The bracket of the actual degree-one bar operator with itself is an
even coderivation on all words. Its square is tested *only* on invariants. -/
def twiceD (hw : 1 < W) (k : Type) [Field k] [CharZero k] (o : Weight.Labels I) :=
  Characteristic.comm 1 1 (D hw k o) (D hw k o)

theorem twice_val (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (x : Words k (Key I)) :
    twiceD hw k o x = (2:k) • D hw k o (D hw k o x) := by
  rw [twiceD,Characteristic.comm,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,one_mul,show koszulSign k 1 = -1 by simp [koszulSign],
    neg_one_smul,sub_neg_eq_add,two_smul]

theorem sign_even (k : Type) [Field k] (g : A → ℤ) :
    signOp (k:=k) g (1+1) = LinearMap.id := by
  apply ext_word
  intro w
  have h : koszulSign k ((1+1) * degree g w) = 1 := by
    rw [koszulSign,if_pos]
    omega
  rw [signOp_word,h,one_smul,LinearMap.id_apply]

theorem twice_rel (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) :
    Relative LinearMap.id LinearMap.id (twiceD hw k o) := by
  have h := (Form.comm (D_form hw k o) (D_form hw k o)).2
  rw [sign_even] at h
  exact h

#print axioms twice_val
#print axioms sign_even
#print axioms twice_rel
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
