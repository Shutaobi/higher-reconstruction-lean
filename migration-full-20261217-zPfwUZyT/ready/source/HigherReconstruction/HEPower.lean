import HigherReconstruction.HEPair

/-!
# Powers of the two parameters control divisibility on the central quotient
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
open FiniteQuotient FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open IsLocalRing
universe u
variable {R M N A B : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
set_option maxHeartbeats 1700000



variable {x y : R}

theorem increase (h : Cech.Time.Regular x M) (n : ℕ) : Cech.Time.Regular (x^n) M := by
  induction n with
  | zero => intro a b e;simpa using e
  | succ n ih =>
    intro a b e
    dsimp only at e
    rw [pow_succ',mul_smul,mul_smul] at e
    exact ih (h e)

namespace Pair
variable (h : Pair x y M)
include h

theorem second_pow (n : ℕ) (a b : M) (e : y^n • a = x • b) : ∃ c, x • c = a := by
  induction n generalizing b with
  | zero => exact ⟨b,by simpa using e.symm⟩
  | succ n ih =>
    rw [pow_succ',mul_smul] at e
    obtain ⟨c,hc⟩ := h.second _ _ e
    exact ih c hc.symm

theorem powers (m n : ℕ) : Pair (x^m) (y^n) M := by
  refine ⟨increase h.first m,?_⟩
  intro a b e
  induction m generalizing a b with
  | zero => exact ⟨a,by simp⟩
  | succ m ih =>
    rw [pow_succ',mul_smul] at e
    obtain ⟨c,rfl⟩ := h.second_pow n a _ e
    rw [smul_comm (y^n)] at e
    obtain ⟨d,hd⟩ := ih c b (h.first e)
    exact ⟨d,by rw [pow_succ',mul_smul,hd]⟩

#print axioms powers
end Pair

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift

