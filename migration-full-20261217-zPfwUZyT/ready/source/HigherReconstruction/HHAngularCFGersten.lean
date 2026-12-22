import HigherReconstruction.HHAngularCFBrace

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration


namespace Unsuspend
variable {S : Type} (g : S → ℤ)

def move : Taylor.Co k S ≃ₗ[k] Taylor.Co k S where
  toFun := shunt g
  invFun := shunt g
  left_inv := shunt_twice g
  right_inv := shunt_twice g
  map_add' := by intro f h; funext w; exact smul_add _ _ _
  map_smul' := by intro t f; funext w; exact smul_comm _ t _

def gersten (p q : ℤ) (f h : Taylor.Co k S) : Taylor.Co k S :=
  ordinaryBrace g q f h - koszulSign k (p*q) • ordinaryBrace g p h f

/-- The Q₂ convention from CF A.8 p.29:
p=|γ|-2n+1 for the first inserted collection of n inputs. -/
def Q₂ (p q : ℤ) (f h : Taylor.Co k S) : Taylor.Co k S :=
  koszulSign k p • gersten g p q f h

variable {g} {p q : ℤ} {f h : Taylor.Co k S}

theorem move_gersten (gf : ArrayGraded g p f) (gh : ArrayGraded g q h) :
    move g (gersten g p q f h) =
      Taylor.bracket g p q (move g f) (move g h) := by
  rw [gersten,map_sub,map_smul]
  exact congrArg₂ (· - ·) (shunt_ordinaryBrace g q f h gh)
    (congrArg (koszulSign k (p*q) • ·) (shunt_ordinaryBrace g p h f gf))

theorem move_Q₂ (gf : ArrayGraded g p f) (gh : ArrayGraded g q h) :
    move g (Q₂ g p q f h) =
      -(Weight.χ k (p-1) • Taylor.bracket g p q (move g f) (move g h)) := by
  rw [Q₂,map_smul,move_gersten gf gh,← neg_smul]
  congr 1
  exact (show Weight.χ k p = -Weight.χ k (p-1) by
    simpa using Weight.sign_step (k:=k) (p-1))

theorem move_bracket (gf : ArrayGraded g p f) (gh : ArrayGraded g q h) :
    move g (Weight.χ k (p-1) • Taylor.bracket g p q f h) =
      -Q₂ g p q (move g f) (move g h) := by
  apply (move g).injective
  have hinv (x : Taylor.Co k S) : move g (move g x) = x := shunt_twice g x
  have gm {x : Taylor.Co k S} {r : ℤ} (h : ArrayGraded g r x) :
      ArrayGraded g r (move g x) := shunt_graded g r x h
  rw [hinv,map_neg,move_Q₂ (gm gf) (gm gh),neg_neg,hinv,hinv]

#print axioms move_gersten
#print axioms move_Q₂
#print axioms move_bracket
end Unsuspend
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
