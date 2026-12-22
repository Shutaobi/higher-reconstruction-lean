import HigherReconstruction.OddRoofPolyPath
/-! The same sign convention is used for coefficient multiplication,
for the exterior parity, and for the shifted Lie degree. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


def χ (k : Type*) [Field k] (a : ℤ) : k := if a % 2 = 0 then 1 else -1

theorem sign_congr {a b : ℤ} (h : a % 2 = b % 2) : χ k a = χ k b := by
  simp only [χ,h]

theorem sign_step (a : ℤ) : χ k (a+1) = -χ k a := by
  unfold χ
  split <;> split <;> first | omega | rfl | rw [neg_neg]

theorem sign_sum (a b : ℤ) : χ k (a+b) = χ k a * χ k b := by
  unfold χ
  split <;> split <;> split <;> first | omega | simp

theorem sign_square (a : ℤ) : χ k a * χ k a = 1 := by
  unfold χ
  split <;> simp

theorem sign_act (k : Type*) [Field k] {R : Type*} [Ring R] [Module k R] (n : ℕ) (x : R) :
    (-1 : R)^n * x = χ k n • x := by
  induction n with
  | zero => simp [χ]
  | succ n ih =>
    rw [pow_succ',mul_assoc,neg_one_mul,ih,Nat.cast_succ,sign_step,neg_smul]

theorem sign_exchange {R : Type*} [CommRing R] [Module k R]
    {m n : ℕ} {d : ℤ} (h : ((m:ℤ)+n) % 2 = d % 2) (x y : R) :
    (-1 : R)^m*x*y = χ k d • ((-1 : R)^n*y*x) := by
  have e : χ k m = χ k d * χ k n := by
    rw [← sign_sum]
    exact sign_congr (by omega)
  rw [mul_assoc,mul_assoc,sign_act k,sign_act k,mul_comm y x,e,mul_smul]

def Colour (a : ℤ) (p : Poly k I) : Prop :=
  ∀ s, p s ≠ 0 → (s.card:ℤ) % 2 = a % 2

theorem Grade.colour {a : ℤ} {p : Poly k I} (h : Grade a p) :
    Colour (a+1) p := fun s => h.parity s

theorem sign_compose {a b x y : ℤ} (h : a % 2 = x % 2) (t : b % 2 = y % 2) :
    (a*b) % 2 = (x*y) % 2 := by
  rw [Int.mul_emod,Int.mul_emod x y,h,t]

#print axioms sign_congr
#print axioms sign_step
#print axioms sign_sum
#print axioms sign_square
#print axioms sign_act
#print axioms sign_exchange
#print axioms Grade.colour
#print axioms sign_compose
end HigherReconstruction.OddRoof.DiscChart.Weight
