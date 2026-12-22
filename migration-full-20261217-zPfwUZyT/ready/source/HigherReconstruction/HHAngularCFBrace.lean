import HigherReconstruction.HHAngularCFPassage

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


def shunt (f : Taylor.Co k S) : Taylor.Co k S := fun w => koszulSign k (twist g w) • f w

theorem shunt_twice (f : Taylor.Co k S) : shunt g (shunt g f) = f := by
  funext w
  simp only [shunt,← mul_smul]
  change (Weight.χ k (twist g w) * Weight.χ k (twist g w)) • f w = f w
  rw [Weight.sign_square,one_smul]

theorem shunt_graded (p : ℤ) (f : Taylor.Co k S) (h : ArrayGraded g p f) :
    ArrayGraded g p (shunt g f) := by
  intro w a ha
  exact h w a (Finsupp.support_smul ha)

def ordinaryBrace (q : ℤ) (f h : Taylor.Co k S) : Taylor.Co k S := fun w =>
  ((Taylor.allCuts w).map fun c =>
    koszulSign k (bullet g q c.1 c.2.1 c.2.2) •
      Finsupp.linearCombination k (fun a => f (c.1 ++ a::c.2.2)) (h c.2.1)).sum

theorem shunt_ordinaryBrace (q : ℤ) (f h : Taylor.Co k S)
    (gh : ArrayGraded g q h) :
    shunt g (ordinaryBrace g q f h) =
      Taylor.brace g (shunt g f) [(q,shunt g h)] := by
  funext w
  simp only [shunt,ordinaryBrace,Taylor.brace,Taylor.aux,zero_add, List.smul_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,y,r⟩ v
  rw [← Taylor.cuts_eq v]
  simp only [Function.comp_apply,map_smul,Finsupp.linearCombination_apply,Finsupp.sum,smul_sum]
  apply sum_congr rfl
  intro x hx
  rw [smul_comm (h y x) (koszulSign k _)]
  simp only [← mul_smul, ← mul_assoc]
  rw [parity g q l y r x (gh y x hx)]


#print axioms shunt_twice
#print axioms shunt_graded
#print axioms shunt_ordinaryBrace
end Unsuspend
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
