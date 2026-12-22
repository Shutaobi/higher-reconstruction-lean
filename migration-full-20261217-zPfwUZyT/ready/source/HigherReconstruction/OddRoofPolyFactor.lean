import HigherReconstruction.OddRoofPolySign
/-! Three coefficient calculations used in the Leibniz rule for the
odd contraction. In the shared-index case the two nonzero summands
cancel; neither of them may be dropped. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000


variable {R : Type*} [CommRing R]

theorem even_factor (x : R) (a b : ℕ) :
    (-1:R)^(a+b+b)*x = (-1:R)^a*x := by
  rw [add_assoc,← two_mul,pow_add,pow_mul,neg_one_sq,one_pow,mul_one]

theorem factor_left (x y : R) (a b c : ℕ) :
    (-1:R)^(a+b)*((-1:R)^(b+c)*x*y) = (-1:R)^c*((-1:R)^a*x)*y := by
  calc
    _ = (-1:R)^(c+a+b+b)*(x*y) := by simp only [pow_add]; ring
    _ = _ := by rw [even_factor,pow_add]; ring

variable [Module k R]

theorem factor_right {a u m : ℕ} (h : a+u=m) (x y : R) (b c : ℕ) :
    (-1:R)^(a+b)*((-1:R)^(u+c)*x*y) = χ k m • ((-1:R)^c*x*((-1:R)^b*y)) := by
  subst m
  rw [← sign_act k]
  simp only [pow_add]
  ring

theorem factor_collision {a u m : ℕ} (h : a+u=m) (x y : R) (b c : ℕ) :
    (-1:R)^(u+c)*((-1:R)^a*x)*y + χ k ((m+1 : ℕ):ℤ) •
      ((-1:R)^(b+c)*x*((-1:R)^b*y)) = 0 := by
  have q : (-1:R)^(b+c)*x*((-1:R)^b*y) = (-1:R)^c*(x*y) := by
    rw [← even_factor (x*y) c b]
    simp only [pow_add]
    ring
  rw [q,← sign_act k,← h,pow_succ',pow_add,pow_add]
  ring

#print axioms even_factor
#print axioms factor_left
#print axioms factor_right
#print axioms factor_collision
end HigherReconstruction.OddRoof.DiscChart.Weight
