import HigherReconstruction.OddRoofFrames

/-! Every crossing at the left edge of the prism. The free degree p
is the degree of a suspended cochain; no homogeneity of its value is
needed for these identities. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

def F (p : ℤ) (i : Bool) : Module.End k (A P) :=
  koszulSign k (p*(bit i-1)) • (d P).mul (qi P i)

theorem F_eq (p : ℤ) (i : Bool) (x : A P) :
    F P p i x = koszulSign k (p*(bit i-1)) • (d P).mul (qi P i) x := rfl

theorem F_step (p : ℤ) (i : Bool) (x : A P) :
    F P (p+1) i x = -(koszulSign k (bit i) • F P p i x) := by
  have h : koszulSign k (bit i-1) = -koszulSign k (bit i) := by
    rw [neg_sign,show bit i+1=bit i-1+2*1 by omega,sign_even]
  rw [F_eq,F_eq,add_mul,one_mul,koszulSign_add,h,mul_smul,neg_smul,smul_neg,smul_comm]

theorem F_bar (p : ℤ) (i : Bool) (x : A P) :
    F P (p+1) i (-(koszulSign k (bit i) • x)) = F P p i x := by
  rw [map_neg,map_smul,F_step,smul_neg,neg_neg,sign_smul_involutive]

theorem F_move (p : ℤ) (i : Bool) (x y : A P) :
    (d P).mul (θ (gr P) 1 (F P p i x)) y =
      -(F P (p+1) i ((d P).mul (θ (gr P) 1 x) y)) := by
  rw [F_step,neg_neg,F_eq,F_eq,map_smul,theta_mul,theta_qi,one_mul,
    map_smul,LinearMap.smul_apply,map_smul,LinearMap.smul_apply,map_smul,
    LinearMap.smul_apply,RawDG.assoc (d P) (qi P i),smul_comm]

theorem F_head (p : ℤ) (i : Bool) (x : A P) :
    koszulSign k p • F P (p+1) i ((d P).mul (θ (gr P) (p+1) (q P i)) x) = -x := by
  rw [theta_q,map_smul,LinearMap.smul_apply,F_eq,map_smul,once,smul_smul,smul_smul,
    ← koszulSign_add,← koszulSign_add,
    show p+(p+1)*(bit i-1)+(p+1)*bit i = -1+2*((p+1)*bit i) by ring,
    sign_even,sign_neg_one,neg_one_smul]

theorem theta_Xp (p : ℤ) (i j : Bool) (x : A P) :
    θ (gr P) p (X P i j x) =
      koszulSign k (p*(bit i+bit j)) • X P i j (θ (gr P) p x) := by
  rw [X_eq,map_smul,theta_mul,theta_mul,theta_q,theta_qi,map_smul,map_smul,
    LinearMap.smul_apply,map_smul,LinearMap.smul_apply,X_eq,mul_add,koszulSign_add,
    mul_smul,smul_comm (koszulSign k (bit i)) (koszulSign k (p*bit j)),
    smul_comm (koszulSign k (bit i)) (koszulSign k (p*bit i)),
    smul_comm (koszulSign k (p*bit j)) (koszulSign k (p*bit i))]

theorem F_pass (p : ℤ) (i j : Bool) (x y : A P) :
    F P (p+1) i ((d P).mul (θ (gr P) (p+1) (Y P i j x)) y) =
      (d P).mul (θ (gr P) p x) (F P p j y) := by
  have sign :
      -(koszulSign k ((p+1)*(bit i-1)) * (koszulSign k (p*(bit i+bit j)) *
        koszulSign k (bit i))) = koszulSign k (p*(bit j-1)) := by
    rw [← koszulSign_add,← koszulSign_add,neg_sign,
      show (p+1)*(bit i-1)+(p*(bit i+bit j)+bit i)+1 = p*(bit j-1)+2*((p+1)*bit i) by ring,
      sign_even]
  rw [Y_eq,map_neg,theta_add,theta_twice,theta_Xp,map_neg,LinearMap.neg_apply,
    map_smul,LinearMap.smul_apply,X_eq,map_smul,LinearMap.smul_apply,
    F_eq,map_neg,map_smul,map_smul,RawDG.assoc (d P) _ (qi P j),
    RawDG.assoc (d P) (q P i),once,F_eq,map_smul]
  rw [← sign,neg_smul,mul_smul,mul_smul,smul_neg]

#print axioms F_bar
#print axioms F_move
#print axioms F_head
#print axioms F_pass
end Prism
end Taylor
end HigherReconstruction.OddRoof
