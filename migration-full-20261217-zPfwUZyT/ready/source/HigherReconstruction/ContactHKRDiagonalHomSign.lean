import HigherReconstruction.ContactHKRTrueAxis
import HigherReconstruction.HHBarMonoBasis

/-! Degreewise Hom into the actual even algebra: a homogeneous value
of a lowered small cell cancels its two sides with the graded
extension sign. This sign statement is independent of a resolution
comparison theorem. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open Finset HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

omit [CharZero k] in
theorem theta_wedge (i : I) (w : List I) :
    theta k i * wedge k w = parity k (w.length:ℤ) • (wedge k w * theta k i) := by
  induction w with
  | nil => simp [wedge,parity]
  | cons j w ih =>
    have sw : theta k i * theta k j = parity k 1 • (theta k j * theta k i) := by
      simpa only [axis,axisDegree,mul_one] using
        (axis_swap (k:=k) (some j) (some i))
    rw [wedge_cons,← mul_assoc,sw,smul_mul_assoc,mul_assoc,ih,mul_smul_comm,
      mul_assoc,smul_smul,List.length_cons,Nat.cast_succ,parity_add,mul_comm]

theorem theta_basis (P : Palette k I) (i : I) (z : P.S × ℤ) :
    theta k i * P.basic z = parity k (wt false P.g z+1) • (P.basic z * theta k i) := by
  have h : parity k (wt false P.g z+1) = parity k (P.size z.1 : ℤ) := by
    have h' : wt false P.g z+1 = 2*z.2+(P.size z.1:ℤ) := by simp [wt,Palette.g,step]; omega
    rw [h',parity_add]
    have hp : parity k (2*z.2) = 1 := (show Even (2*z.2) from ⟨z.2,by ring⟩).neg_one_zpow
    rw [hp,one_mul]
  rw [h,P.basic_eq]
  change theta k i * (period k z.2 • z.1.val) =
    parity k (P.size z.1 : ℤ) • ((period k z.2 • z.1.val)*theta k i)
  rw [mul_smul_comm,smul_mul_assoc,← P.word_eq z.1,theta_wedge,smul_comm]
  rfl

theorem theta_piece (P : Palette k I) (i : I) (d : ℤ) (x : Exterior k I)
    (hx : x ∈ piece k I d) :
    theta k i * x = parity k d • (x * theta k i) := by
  have repr : Finsupp.linearCombination k P.basic (P.basic.repr x) = x :=
    P.basic.linearCombination_repr x
  rw [← repr,Finsupp.linearCombination_apply,Finsupp.sum,mul_sum,sum_mul,smul_sum]
  apply sum_congr rfl
  intro z hz
  have h := P.evenFrame.support hx z hz
  change wt false P.g z+1=d at h
  rw [mul_smul_comm,theta_basis,h,smul_mul_assoc,smul_comm]

theorem lowered_face_zero (P : Palette k I) (c : Option I) (d e : ℤ)
    (x : Exterior k I) (hx : x ∈ piece k I (d+e)) (hp : c = none → e=0) :
    parity k (d*axisDegree c) • (axis k c * x) -
      parity k e • (x * axis k c) = 0 := by
  cases c with
  | none =>
    have h₁ : Even (d*axisDegree (none : Option I)) := ⟨d,by simp [axisDegree,mul_two]⟩
    have hc : Commute (axis k (none : Option I)) x := Algebra.commutes _ _
    rw [show parity k (d*axisDegree (none : Option I))=1 from h₁.neg_one_zpow,one_smul,hc.eq]
    rw [hp rfl,show parity k 0=1 by simp [parity],one_smul,sub_self]
  | some i =>
    rw [axisDegree,mul_one]
    change parity k d • (theta k i*x) - parity k e • (x*theta k i) = 0
    rw [theta_piece P i (d+e) x hx,smul_smul,parity_add,← mul_assoc,parity_sq,one_mul,sub_self]

#print axioms theta_piece
end HigherReconstruction.ContactFormal.HKR
