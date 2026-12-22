import HigherReconstruction.HHBarCharContractions
import Mathlib.Algebra.GroupWithZero.Action.Units

/-!
# §2.4: the perturbed point is a genuine factorization

Only the omitted-coordinate condition eᵢ(v)=0 is required for
closure in D=ιₐ+εᵥ. Oddness, not a list of special cubics, suffices.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.Point
open HigherReconstruction.CompletedDiagonalOperators

variable {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (e : I → Module.Dual R V)

variable {X Y D W : Ops R V} {a : Module.Dual R V} {v : V} {n : ℕ}

theorem delta_mono (h : ∀ i, delta D (contract (e i)) = 0) (w : List I) :
    delta D (mono e w) = 0 := by
  induction w with
  | nil => rw [mono_nil,delta_apply,map_one,mul_one,one_mul,sub_self]
  | cons i w ih => rw [mono_cons,delta_mul,h,ih,zero_mul,mul_zero,zero_add]

theorem delta_E (h : ∀ i, delta D (contract (e i)) = 0) (hx : X ∈ E e n) :
    delta D X = 0 := by
  induction hx using Submodule.span_induction with
  | mem _ hz => obtain ⟨w,_,rfl⟩ := hz; exact delta_mono e h w
  | zero => rw [map_zero]
  | add _ _ _ _ hy hz => rw [map_add,hy,hz,zero_add]
  | smul _ _ _ hy => rw [map_smul,hy,smul_zero]

theorem omitted (h : ∀ i, e i v = 0) (hx : X ∈ E e n) :
    delta (factorization a v) X = 0 := by
  apply delta_E e _ hx
  intro i
  rw [delta_contract,h,scalar,map_zero]

theorem contract_closed (i : I) (hx : X ∈ E e n) :
    delta (contract (e i)) X = 0 := by
  apply delta_E e _ hx
  intro j
  rw [delta_apply,parity_contract,negmul,sub_neg_eq_add,contract_anticommutes]

theorem odd_central (hx : X ∈ E e n) (odd : parity X = -X) (i : I) :
    delta X (contract (e i)) = 0 := by
  have h := contract_closed e i hx
  rw [delta_apply,odd,negmul,sub_neg_eq_add] at h
  rw [delta_apply,parity_contract,negmul,sub_neg_eq_add,add_comm,h]

theorem odd_square (two : IsUnit (2:R)) (hw : W ∈ E e n) (odd : parity W = -W) :
    W * W = 0 := by
  have h := delta_E e (odd_central e hw odd) hw
  rw [delta_apply,odd,negmul,sub_neg_eq_add] at h
  apply two.smul_eq_zero.mp
  rw [two_smul]; exact h

theorem twisted_odd (D W : Ops R V) (od : parity D = -D) (ow : parity W = -W) (t : R) :
    parity (D+t • W) = -(D+t • W) := by
  rw [map_add,map_smul,od,ow,smul_neg,neg_add]

theorem twisted_square (two : IsUnit (2:R)) (closed : delta D W = 0)
    (hw : W ∈ E e n) (odd : parity W = -W) (t : R) :
    (D+t • W)*(D+t • W) = D*D := by
  rw [delta_apply,odd,negmul,sub_neg_eq_add] at closed
  rw [add_mul,mul_add,mul_add,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,odd_square e two hw odd,smul_zero,smul_zero,add_zero,
    add_assoc,← smul_add,closed,smul_zero,add_zero]

theorem factorization_twist (a : Module.Dual R V) (v : V) (h : ∀ i, e i v = 0)
    (two : IsUnit (2:R)) (hw : W ∈ E e n) (odd : parity W = -W) (t : R) :
    let T := factorization a v + t • W
    parity T = -T ∧ T*T = scalar (a v) ∧ ∀ z, delta T (delta T z) = 0 := by
  have od := twisted_odd _ _ (factorization_odd a v) odd t
  have sq := (twisted_square e two (omitted e (a:=a) h hw) hw odd t).trans
    (factorization_square a v)
  exact ⟨od,sq,fun z => delta_square_of_scalar _ z _ od sq⟩

#print axioms omitted
#print axioms odd_square
#print axioms factorization_twist
end HigherReconstruction.Characteristic.Point
