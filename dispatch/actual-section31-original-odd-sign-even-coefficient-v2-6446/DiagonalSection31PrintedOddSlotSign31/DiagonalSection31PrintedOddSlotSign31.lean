import HigherReconstruction.HHBarUnfoldBase

/-! Lift a single fixed literal suspended insertion site. The integer
correction to the existing crossing and Koszul exponents is even. This
is local on the original word, before any polynomial or cut summation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation

variable {A : Type*}

theorem printedOddSlotExponent31 (g : A → ℤ) (l b r : List (A × ℤ))
    (z : A × ℤ) (p c : ℤ)
    (hp : wt true g z = degree (wt true g) b + p)
    (hq : z.2 = charge true b + 2*c) :
    cross true g b + (cross true g (l ++ ([z] ++ r)) + p*degree (wt true g) l) =
      cross true g (l ++ (b ++ r)) + p*origin g l +
        2*((p-c)*charge true l + c*origin g r) := by
  have oz : origin g [z] = g z.1 := by simp [origin,degree]
  have qz : charge true [z] = z.2 := by simp [charge,step]
  have dz : g z.1 = origin g b + p - 2*c := by
    rw [wt,step,one_mul,degree_wt,hq] at hp
    omega
  rw [cross_append true g l ([z] ++ r),cross_append true g [z] r,
    cross_append true g l (b ++ r),cross_append true g b r,degree_wt,
    origin_append g [z] r,origin_append g b r,oz,qz,cross_one,dz,hq]
  ring

theorem printedOddSlotSign31 {k : Type*} [Field k]
    (g : A → ℤ) (l b r : List (A × ℤ)) (z : A × ℤ) (p c : ℤ)
    (hp : wt true g z = degree (wt true g) b + p)
    (hq : z.2 = charge true b + 2*c) :
    koszulSign k (cross true g b +
      (cross true g (l ++ ([z] ++ r)) + p*degree (wt true g) l)) =
    koszulSign k (cross true g (l ++ (b ++ r)) + p*origin g l) := by
  rw [printedOddSlotExponent31 g l b r z p c hp hq,
    HigherReconstruction.BarDesuspension.sign_even]

#print axioms printedOddSlotExponent31
#print axioms printedOddSlotSign31
end HigherReconstruction.Characteristic.Unfold
