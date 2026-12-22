import HigherReconstruction.GTSurface
import HigherReconstruction.D5GeoMFOddShift

/-!
# Turning a matrix factorization and its odd maps
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u
variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 1200000

variable {f : S}

variable {N : Type u} [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower S R N]



namespace MF
variable (B : MF S f m n)

/-- Exchange the two free terms. Multiplying one term by −1 identifies
this with the convention in which the shifted differential changes sign. -/
def turn : MF S f n m := ⟨B.d₁,B.d₀,B.d₁₀,B.d₀₁⟩

theorem turn_twice : B.turn.turn = B := rfl

variable [Algebra K S]

def switchOdd (a : B.ZU K) : B.turn.ZU K := by
  refine ⟨(a.val.2,a.val.1),?_⟩
  change B.turn.d (a.val.2,a.val.1) = 0
  exact congrArg Prod.swap (B.d_z a)

theorem switch_twice (a : B.ZU K) :
    B.turn.switchOdd (B.switchOdd a) = a := rfl

theorem shifted_boundary (a b : B.ZU K)
    (u : ∃ c : U S n m,
      B.turn.d c = (B.turn.zUU (B.switchOdd a) (B.switchOdd b)).val -
        (B.turn.unity K).val) :
    ∃ c : U S m n, B.d c = (B.zUU a b).val - (B.unity K).val := by
  obtain ⟨c,hc⟩ := u
  exact ⟨c.swap,congrArg Prod.swap hc⟩

#print axioms switchOdd
#print axioms shifted_boundary
end MF

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre

