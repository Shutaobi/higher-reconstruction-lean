import HigherReconstruction.OddRoofAction
import HigherReconstruction.OddRoofBrace

/-! E₀ and E₁ are transported to the actual homogeneous Laurent bases.
The odd sector uses the twisted Clifford product, not a supercommutative
algebra with q²=0. The substitution law uses ALL input words; in
particular, Homs are not required to be linear over the period ring. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 600000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
variable {T X : Type*} [AddCommGroup X] [Module k X]

theorem unrepr (B : Module.Basis T k X) (a : T) (c : k) :
    B.repr.symm (Finsupp.single a c) = c • B a := by
  apply B.repr.injective
  rw [LinearEquiv.apply_symm_apply,map_smul,B.repr_self,Finsupp.smul_single,smul_eq_mul,mul_one]

def twice (z : T × ℤ) : T × ℤ := (z.1,2*z.2)
def chargeQ : T × ℤ → ℤ := Prod.snd
def zeroQ : T × ℤ → ℤ := fun _ => 0

theorem deg_zero (w : List (T × ℤ)) : degree zeroQ w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa only [degree, List.map_cons,List.sum_cons,zeroQ,zero_add] using ih

theorem doubled_degree (g : T → ℤ) (x : T × ℤ) : wt true g (twice x) = wt false g x := by
  simp [wt,twice,step]

variable [CharZero k]
variable (P : Palette k I)

theorem q_basis (z : P.S × ℤ) :
    sigma (P.odd z) = koszulSign k (chargeQ z) • P.odd z := by
  rw [P.odd_eq]; exact sigma_side _ _

theorem u_basis (z : P.S × ℤ) :
    P.odd (twice z) = base (P.basic z) := by
  obtain ⟨a,i⟩ := z
  rw [P.odd_eq,P.basic_eq]
  change side (2*i) a.val = _
  rw [side_even]; rfl

theorem decode_sigma (z : Letters k (P.S × ℤ)) :
    P.odd.repr.symm (push id chargeQ z) = sigma (P.odd.repr.symm z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b h₁ h₂ => rw [map_add,map_add,h₁,h₂,map_add,map_add]
  | single a r => rw [push_single,unrepr,unrepr,map_smul,q_basis,mul_smul]; rfl

theorem decode_base (z : Letters k (P.S × ℤ)) :
    P.odd.repr.symm (push twice zeroQ z) = base (P.basic.repr.symm z) := by
  change _ = liftL _
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b h₁ h₂ => rw [map_add,map_add,h₁,h₂,map_add,map_add]
  | single a r =>
    rw [push_single,zeroQ,sign_zero,mul_one,unrepr,unrepr,map_smul,u_basis]
    rfl

def Fixed (f : Co k (T × ℤ)) := rel id chargeQ 0 f f

omit [CharZero k] in
theorem fixed_iff (f : Co k (T × ℤ)) :
    Fixed f ↔ ∀ w, push id chargeQ (f w) = koszulSign k (degree chargeQ w) • f w := by
  simp [Fixed,rel]

def restrict : Co k (P.S × ℤ) →ₗ[k] Co k (P.S × ℤ) where
  toFun f w := P.basic.repr ((P.odd.repr.symm (f (w.map twice))).fst)
  map_add' f h := by funext w; simp
  map_smul' c f := by funext w; simp

theorem restrict_normal {f : Co k (P.S × ℤ)} (h : norm (P.u,0) f) :
    norm (P.u,0) (restrict P f) := by
  intro w hw
  have e : (P.u,0) ∈ w.map twice := List.mem_map.mpr ⟨_,hw,by simp [twice]⟩
  change P.basic.repr ((P.odd.repr.symm (f (w.map twice))).fst) = 0
  rw [h _ e,map_zero,fst_zero,map_zero]

omit [CharZero k] in
theorem sign_twice (w : List (T × ℤ)) : koszulSign k (degree chargeQ (w.map twice)) = 1 := by
  induction w with
  | nil => exact sign_zero
  | cons a w ih =>
    have h : degree chargeQ ((a::w).map twice) = 2*a.2 + degree chargeQ (w.map twice) := by
      simp [degree,chargeQ,twice]
    rw [h,add_comm,sign_even,ih]

theorem fixed_output {f : Co k (P.S × ℤ)} (hf : Fixed f) (w : List (P.S × ℤ)) :
    sigma (P.odd.repr.symm (f (w.map twice))) = P.odd.repr.symm (f (w.map twice)) := by
  rw [← decode_sigma,(fixed_iff _).mp hf,sign_twice,one_smul]

theorem strict {f : Co k (P.S × ℤ)} (hf : Fixed f) :
    rel twice zeroQ 0 (restrict P f) f := by
  intro w
  rw [deg_zero,zero_add,sign_zero,one_smul]
  apply P.odd.repr.symm.injective
  rw [decode_base]
  change base (P.basic.repr.symm
    (P.basic.repr ((P.odd.repr.symm (f (w.map twice))).fst))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact ((sigma_fixed _).mp (fixed_output P hf w)).symm

theorem determined {f h : Co k (P.S × ℤ)} (hf : rel twice zeroQ 0 h f) :
    restrict P f = h := by
  funext w
  have e := hf w
  rw [deg_zero,zero_add,sign_zero,one_smul] at e
  change P.basic.repr ((P.odd.repr.symm (f (w.map twice))).fst) = h w
  rw [← e,decode_base,fst_base,LinearEquiv.apply_symm_apply]

#print axioms decode_sigma
#print axioms decode_base
#print axioms restrict_normal
#print axioms strict
#print axioms determined
end Taylor
end HigherReconstruction.OddRoof
