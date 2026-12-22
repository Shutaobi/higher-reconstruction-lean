import HigherReconstruction.D5Formal
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Degree.Domain

/-! The square/non-square cancellation excluded in the Dec 15 source,
lines 4156–4163. We use degree in Y mod 2 instead of prime multiplicity. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.ParityCancellation

inductive Other where | t | z | x

def splitY : V ≃ Option Other where
  toFun
    | .t => some .t
    | .y => none
    | .z => some .z
    | .x => some .x
  invFun
    | none => .y
    | some .t => .t
    | some .z => .z
    | some .x => .x
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with _ | v <;> first | rfl | cases v <;> rfl

@[simp] theorem splitY_y : splitY V.y = none := rfl
@[simp] theorem splitY_t : splitY V.t = some Other.t := rfl

variable {K : Type*} [CommRing K] [IsDomain K]

def asY : MvPolynomial V K ≃ₐ[K] Polynomial (MvPolynomial Other K) :=
  (MvPolynomial.renameEquiv K splitY).trans (MvPolynomial.optionEquivLeft K Other)

omit [IsDomain K] in
theorem linear_Y {A : K} (hA : A ≠ 0) (B : K) :
    Polynomial.natDegree
      (asY (MvPolynomial.C A * MvPolynomial.X V.y +
        MvPolynomial.C B * MvPolynomial.X V.t ^ 4)) = 1 := by
  have hC : MvPolynomial.C (σ := Other) A ≠ 0 := by
    simpa only [ne_eq, MvPolynomial.C_eq_zero] using hA
  change Polynomial.natDegree ((MvPolynomial.optionEquivLeft K Other)
    ((MvPolynomial.renameEquiv K splitY)
      (MvPolynomial.C A * MvPolynomial.X V.y +
        MvPolynomial.C B * MvPolynomial.X V.t ^ 4))) = 1
  simp only [map_add,map_mul,map_pow,MvPolynomial.renameEquiv_apply,MvPolynomial.rename_C,
    MvPolynomial.rename_X,MvPolynomial.optionEquivLeft_C,MvPolynomial.optionEquivLeft_X_none,
    MvPolynomial.optionEquivLeft_X_some,splitY_y,splitY_t]
  have eqn : Polynomial.C (MvPolynomial.C B) * Polynomial.C (MvPolynomial.X Other.t) ^ 4 =
      Polynomial.C (MvPolynomial.C B * MvPolynomial.X Other.t ^ 4) := by
    rw [map_mul,map_pow]
  rw [eqn]
  have hx := Polynomial.natDegree_C_mul_X (MvPolynomial.C (σ:=Other) A) hC
  exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt
    (by rw [Polynomial.natDegree_C, hx]; decide)).trans hx

theorem no_square_cancel {A B : K} (hA : A ≠ 0)
    {P Z : MvPolynomial V K} (hZ : Z ≠ 0) :
    P^2 + (MvPolynomial.C A * MvPolynomial.X V.y +
      MvPolynomial.C B * MvPolynomial.X V.t ^ 4) * Z^2 ≠ 0 := by
  intro h
  let L : MvPolynomial V K :=
    MvPolynomial.C A * MvPolynomial.X V.y + MvPolynomial.C B * MvPolynomial.X V.t ^ 4
  have eqn : asY (K:=K) P ^ 2 = -(asY L * asY Z ^ 2) := by
    apply eq_neg_of_add_eq_zero_left
    change P^2 + L * Z^2 = 0 at h
    simpa only [map_add,map_mul,map_pow,map_zero] using congrArg (asY (K:=K)) h
  have hL : (asY L) ≠ 0 := by
    intro hz
    have hd := linear_Y hA B
    change (asY L).natDegree = 1 at hd
    rw [hz, Polynomial.natDegree_zero] at hd
    omega
  have hz : asY (K:=K) Z ^ 2 ≠ 0 :=
    pow_ne_zero _ (fun x => hZ (asY.injective (by simpa only [map_zero] using x)))
  have hdeg := congrArg Polynomial.natDegree eqn
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_neg, Polynomial.natDegree_mul hL hz,
    Polynomial.natDegree_pow, show (asY L).natDegree = 1 from linear_Y hA B] at hdeg
  omega

theorem no_square_cancel_series {A B : K} (hA : A ≠ 0)
    {P Z : MvPolynomial V K} (hZ : Z ≠ 0) :
    (P : S K)^2 + (MvPowerSeries.C A * MvPowerSeries.X V.y +
      MvPowerSeries.C B * MvPowerSeries.X V.t ^ 4) * (Z : S K)^2 ≠ 0 := by
  intro h
  apply no_square_cancel (P:=P) (Z:=Z) hA hZ
  apply (MvPolynomial.coe_injective V K)
  simpa using h

end HigherReconstruction.D5Contact.Formal.ParityCancellation
#print axioms HigherReconstruction.D5Contact.Formal.ParityCancellation.linear_Y
#print axioms HigherReconstruction.D5Contact.Formal.ParityCancellation.no_square_cancel
#print axioms HigherReconstruction.D5Contact.Formal.ParityCancellation.no_square_cancel_series
