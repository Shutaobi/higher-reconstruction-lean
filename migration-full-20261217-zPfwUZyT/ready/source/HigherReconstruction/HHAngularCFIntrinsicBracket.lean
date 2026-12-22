import HigherReconstruction.HHAngularCFPolynomialTest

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



namespace Cross
namespace Matrix
namespace Intrinsic
open Grid.Sym Grid.Sym.Power Grid.Sym.Power.Slice
open Unsuspend (susp ordinaryBrace gersten)


variable (P : Palette k I)

def rung (q : ℤ) : Arrays P →ₗ[k] Arrays P →ₗ[k] Arrays P :=
  LinearMap.mk₂ k (ordinaryBrace (Unsuspend.susp P) q)
    (by
      intro f g h
      funext w
      simp only [ordinaryBrace,Pi.add_apply,Finsupp.linearCombination_apply,
        Finsupp.sum,smul_add,sum_add_distrib,List.sum_map_add])
    (by
      intro a f h
      funext w
      simp only [ordinaryBrace,Pi.smul_apply,Finsupp.linearCombination_apply,Finsupp.sum,
        List.smul_sum,List.map_map,smul_sum]
      apply congrArg List.sum
      apply List.map_congr_left
      intro c _
      simp only [Function.comp_apply,smul_sum]
      apply sum_congr rfl
      intro z _
      rw [smul_comm _ a,smul_comm _ a])
    (by
      intro f g h
      funext w
      simp only [ordinaryBrace,Pi.add_apply,map_add,smul_add,List.sum_map_add])
    (by
      intro a f h
      funext w
      simp only [ordinaryBrace,Pi.smul_apply,map_smul,List.smul_sum,List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro c _
      rw [Function.comp_apply,smul_comm _ a])

def bracket : Norm.Binary k (Arrays P) (Arrays P) :=
  fun p q => rung P q - koszulSign k (p*q) • (rung P p).flip

theorem bracket_eval (p q : ℤ) (x y : Arrays P) :
    bracket P p q x y = gersten (Unsuspend.susp P) p q x y := rfl

theorem skew (p q : ℤ) (x y : Arrays P) :
    bracket P p q x y = -(Weight.χ k (p*q) • bracket P q p y x) := by
  simp only [bracket_eval,gersten,mul_comm q p]
  rw [smul_sub,smul_smul]
  have e : Weight.χ k (p*q) * koszulSign k (p*q) = 1 := Weight.sign_square _
  rw [e,one_smul,neg_sub]
  rfl

def target : Norm.Binary k (Arrays P) (Arrays P) :=
  Norm.shifted (fun p q => -bracket P p q)

theorem symmetry : Norm.Symmetry (target P) := by
  apply Norm.shift_rule
  intro p q x y
  rw [LinearMap.neg_apply,LinearMap.neg_apply,LinearMap.neg_apply,LinearMap.neg_apply,
    skew P p q,smul_neg]

theorem target_eval (p q : ℤ) (x y : Arrays P) :
    target P p q x y = Unsuspend.Q₂ (Unsuspend.susp P) p q x y := by
  simp only [target,Norm.shifted,LinearMap.smul_apply,LinearMap.neg_apply,smul_neg,
    ← neg_smul,← Weight.sign_step,sub_add_cancel,bracket_eval]
  rfl

#print axioms bracket_eval
#print axioms skew
#print axioms symmetry
#print axioms target_eval
end Intrinsic
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
