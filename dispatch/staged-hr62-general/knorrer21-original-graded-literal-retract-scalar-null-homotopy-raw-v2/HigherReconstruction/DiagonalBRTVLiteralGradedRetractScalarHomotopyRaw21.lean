import HigherReconstruction.DiagonalBRTVEntryFormula

/-! The signed scalar homotopy on the very same matrix retraction.
The two directions have degrees n and -n; the sign of their
middle degree-minus-one composite compensates the graded product. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u
variable {A : Type u} [CommRing A]
variable {X Y Z : Type} [Fintype X] [Fintype Y]

private theorem retractTwistNegIndex21 {M : Type*} [AddCommGroup M] (n : ℤ) (z : M) :
    twist (-n) z = twist n z := by
  unfold twist
  have h : (-n)%2 = 0 ↔ n%2 = 0 := by omega
  by_cases e : n%2 = 0
  · rw [if_pos (h.mpr e),if_pos e]
  · rw [if_neg (fun g => e (h.mp g)),if_neg e]

private theorem retractTwistInvol21 {M : Type*} [AddCommGroup M] (n : ℤ) (z : M) :
    twist n (twist n z) = z := by
  unfold twist
  split <;> simp

private theorem retractTwistMul21 (n : ℤ) (x : Matrix Z X A) (y : Matrix X Y A) :
    twist n x * y = twist n (x*y) := by
  unfold twist
  split
  · rfl
  · exact Matrix.neg_mul x y

private theorem retractMulTwist21 (n : ℤ) (x : Matrix Z X A) (y : Matrix X Y A) :
    x * twist n y = twist n (x*y) := by
  unfold twist
  split
  · rfl
  · exact Matrix.mul_neg x y

theorem literalGradedRetractScalarHomotopyRaw21 [DecidableEq X] [DecidableEq Y]
    (n : ℤ) (a : A) (Dx h : Matrix X X A) (Dy H : Matrix Y Y A)
    (i : Matrix Y X A) (p : Matrix X Y A)
    (hi : Dy * i = twist n (i * Dx)) (hp : Dx * p = twist (-n) (p * Dy))
    (hRet : Dx * h + h * Dx = p * i - 1)
    (hH : Dy * H + H * Dy = a • (1 : Matrix Y Y A)) :
    let t := twist n (p * (H * i)) - a • h
    Dx * t + t * Dx = a • (1 : Matrix X X A) := by
  let q := twist n (p * (H * i))
  have hp' : Dx * p = twist n (p * Dy) := hp.trans (retractTwistNegIndex21 n _)
  have hi' : i * Dx = twist n (Dy * i) :=
    ((congrArg (twist n) hi).trans (retractTwistInvol21 n _)).symm
  have hx₁ : Dx * q = (p * (Dy * H)) * i := by
    change Dx * twist n (p * (H * i)) = _
    rw [retractMulTwist21,← Matrix.mul_assoc,hp',retractTwistMul21,retractTwistInvol21]
    simp only [Matrix.mul_assoc]
  have hx₂ : q * Dx = (p * (H * Dy)) * i := by
    change twist n (p * (H * i)) * Dx = _
    rw [retractTwistMul21,Matrix.mul_assoc,Matrix.mul_assoc,hi',
      retractMulTwist21,retractMulTwist21,retractTwistInvol21]
    simp only [Matrix.mul_assoc]
  have hq : Dx * q + q * Dx = a • (p * i) := by
    rw [hx₁,hx₂,← Matrix.add_mul,← Matrix.mul_add,hH,
      Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  change Dx * (q-a • h) + (q-a • h) * Dx = _
  calc
    _ = (Dx*q+q*Dx) - a • (Dx*h+h*Dx) := by
      rw [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,sub_add_sub_comm,← smul_add]
    _ = _ := by rw [hq,hRet,smul_sub,sub_sub_cancel]

#print axioms literalGradedRetractScalarHomotopyRaw21
end HigherReconstruction.PointRecovery.Morita.Z2
end
