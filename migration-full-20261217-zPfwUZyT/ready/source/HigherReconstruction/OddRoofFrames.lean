import HigherReconstruction.OddRoofSupport

/-! Graded change of frame along a two-object path. Start in state i.
A homogeneous input of q-exponent m takes i to i+m modulo two.
The frame change x ↦ (−1)^i q^i x q^(-j) is even in q. No formal
Morita-invariance assumption is used. -/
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
open scoped TensorProduct
variable (P : Palette k I)

variable {T : Type*}

def bit (i : Bool) : ℤ := if i then 1 else 0
def turn (i : Bool) (n : ℤ) : Bool := if n % 2 = 0 then i else !i
def first (i : Bool) (a : T × ℤ) : Bool := turn i a.2

theorem bit_next (i : Bool) (n : ℤ) :
    bit (turn i n) = (bit i + n) % 2 := by
  cases i <;> unfold turn <;> split <;> simp only [bit,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,if_false,if_true] <;> omega

theorem bit_injective : Function.Injective bit := by
  intro i j
  cases i <;> cases j <;> simp [bit]

theorem turn_add (i : Bool) (m n : ℤ) : turn i (m+n) = turn (turn i m) n := by
  apply bit_injective
  rw [bit_next,bit_next,bit_next]
  omega

theorem turn_even (i : Bool) (n : ℤ) : turn i (2*n) = i := by
  rw [turn,if_pos (by omega)]

theorem turn_unique (i : Bool) (n : ℤ) : turn (turn i n) n = i := by
  rw [← turn_add,show n+n=2*n by omega,turn_even]

abbrev E (P : Palette k I) := P.S × ℤ
abbrev A (P : Palette k I) := L k (E P)
abbrev W (P : Palette k I) := V k (E P)
abbrev d := dg₁ P
abbrev gr := wt true P.g
abbrev q (i : Bool) : A P := letter₀ k (P.u,bit i)
abbrev qi (i : Bool) : A P := letter₀ k (P.u,-bit i)

theorem q_degree (i : Bool) : Grade (gr P) (bit i-1) (q P i) := by
  have h := atom_grade (k:=k) (gr P) (P.u,bit i)
  rwa [show gr P (P.u,bit i) = bit i-1 by
    simp only [gr,wt,step,one_mul,P.unit_grade]; omega] at h

theorem qi_degree (i : Bool) : Grade (gr P) (-bit i-1) (qi P i) := by
  have h := atom_grade (k:=k) (gr P) (P.u,-bit i)
  rwa [show gr P (P.u,-bit i) = -bit i-1 by
    simp only [gr,wt,step,one_mul,P.unit_grade]; omega] at h

theorem once (i : Bool) (x : A P) : (d P).mul (qi P i) ((d P).mul (q P i) x) = x := by
  cases i with
  | false =>
    change (dg₁ P).mul (letter₀ k (P.u,0)) ((dg₁ P).mul (letter₀ k (P.u,0)) x) = x
    rw [(odd_unit P).left,(odd_unit P).left]
  | true => exact (innerUnit P).cancel₁ x

theorem again (i : Bool) (x : A P) : (d P).mul (q P i) ((d P).mul (qi P i) x) = x := by
  cases i with
  | false =>
    change (dg₁ P).mul (letter₀ k (P.u,0)) ((dg₁ P).mul (letter₀ k (P.u,0)) x) = x
    rw [(odd_unit P).left,(odd_unit P).left]
  | true => exact (innerUnit P).cancel₂ x

theorem undo_right (i : Bool) (x : A P) : (d P).mul ((d P).mul x (qi P i)) (q P i) = x := by
  have e := once P i (letter₀ k (P.u,0))
  change (dg₁ P).mul _ ((dg₁ P).mul _ _) = _ at e
  rw [(odd_unit P).right] at e
  rw [RawDG.assoc]
  change (dg₁ P).mul x ((dg₁ P).mul (qi P i) (q P i)) = x
  rw [e,(odd_unit P).right]

theorem theta_q (p : ℤ) (i : Bool) :
    θ (gr P) p (q P i) = koszulSign k (p*bit i) • q P i := by
  rw [theta_grade p (q_degree P i),sub_add_cancel]

theorem theta_qi (p : ℤ) (i : Bool) :
    θ (gr P) p (qi P i) = koszulSign k (p*bit i) • qi P i := by
  rw [theta_grade p (qi_degree P i),sub_add_cancel,
    show p * -bit i = p * bit i + 2 * (-(p*bit i)) by ring,sign_even]

def X (i j : Bool) : Module.End k (A P) :=
  koszulSign k (bit i) • (((d P).mul.flip (qi P j)).comp ((d P).mul (q P i)))

def Y (i j : Bool) : Module.End k (A P) := -((θ (gr P) 1).comp (X P i j))

theorem X_eq (i j : Bool) (x : A P) :
    X P i j x = koszulSign k (bit i) • (d P).mul ((d P).mul (q P i) x) (qi P j) := rfl

theorem Y_eq (i j : Bool) (x : A P) :
    Y P i j x = -(θ (gr P) 1 (X P i j x)) := rfl

theorem X_grade (i j : Bool) {x : A P} {p : ℤ} (hx : Grade (gr P) p x) :
    Grade (gr P) (p+bit i-bit j) (X P i j x) := by
  have h := graded_mul (d P) (graded_mul (d P) (q_degree P i) hx) (qi_degree P j)
  rw [show bit i-1+p+1+(-bit j-1)+1 = p+bit i-bit j by omega] at h
  rw [X_eq]
  exact fun z hz => h z (Finsupp.support_smul hz)

theorem Y_grade (i j : Bool) {x : A P} {p : ℤ} (hx : Grade (gr P) p x) :
    Grade (gr P) (p+bit i-bit j) (Y P i j x) := by
  rw [Y_eq,Grade,Finsupp.support_neg]
  exact theta_preserves 1 (X_grade P i j hx)

theorem remove_q (i j : Bool) (x : A P) :
    (d P).mul (X P i j x) (q P j) = koszulSign k (bit i) • (d P).mul (q P i) x := by
  rw [X_eq,map_smul,LinearMap.smul_apply,undo_right]

theorem X_mul (i j z : Bool) (x y : A P) :
    (d P).mul (X P i j x) (X P j z y) =
      koszulSign k (bit j) • X P i z ((d P).mul x y) := by
  rw [X_eq P j z,map_smul,← RawDG.assoc,← RawDG.assoc,remove_q,map_smul,
    LinearMap.smul_apply,map_smul,LinearMap.smul_apply,RawDG.assoc (d P) (q P i),X_eq]

theorem theta_X (i j : Bool) (x : A P) :
    θ (gr P) 1 (X P i j x) =
      koszulSign k (bit i+bit j) • X P i j (θ (gr P) 1 x) := by
  rw [X_eq,map_smul,theta_mul,theta_mul,theta_q,theta_qi,one_mul,one_mul,
    map_smul,map_smul,LinearMap.smul_apply,map_smul,LinearMap.smul_apply,X_eq,
    koszulSign_add,mul_smul]

theorem Y_theta (i j : Bool) (x : A P) :
    koszulSign k (bit i) • Y P i j (θ (gr P) 1 x) =
      -(koszulSign k (bit j) • X P i j x) := by
  rw [Y_eq,theta_X,theta_twice,koszulSign_add,mul_smul,smul_neg,sign_smul_involutive]

theorem XY (i j z : Bool) (x y : A P) :
    (d P).mul (X P i j x) (Y P j z y) =
      koszulSign k (bit i) • Y P i z ((d P).mul (θ (gr P) 1 x) y) := by
  rw [Y_eq,theta_X,map_neg,map_smul,X_mul,Y_eq,theta_X,theta_mul,theta_twice,
    koszulSign_add,koszulSign_add,mul_smul,mul_smul,smul_neg,
    smul_comm (koszulSign k (bit z)),sign_smul_involutive,sign_smul_involutive]

#print axioms X_grade
#print axioms Y_grade
#print axioms remove_q
#print axioms X_mul
#print axioms theta_X
#print axioms Y_theta
#print axioms XY
end Prism
end Taylor
end HigherReconstruction.OddRoof
