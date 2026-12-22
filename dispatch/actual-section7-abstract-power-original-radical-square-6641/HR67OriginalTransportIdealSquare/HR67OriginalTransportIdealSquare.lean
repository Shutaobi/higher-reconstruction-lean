import HigherReconstruction.GZAdicQuotient

/-! Form the literal ideal square while the ring structure is an
independent local instance. The definition is exactly the usual power. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual.GZ.AdicRadical
universe u v
variable {A : Type u} {B : Type v} [Ring A] [Ring B]

def originalTransportIdealSquare (I : Ideal A) : Ideal A := I ^ (2 : ℕ)

theorem originalTransportIdealSquare_eq_pow_two (I : Ideal A) :
    originalTransportIdealSquare I = I ^ (2 : ℕ) := rfl

theorem ringHom_map_originalTransportIdealSquare_of_map_eq
    (f : A →+* B) (hf : Function.Surjective f) (J : Ideal A) (K : Ideal B)
    (h : Ideal.map f J = K) :
    Ideal.map f (originalTransportIdealSquare J) = originalTransportIdealSquare K := by
  change Ideal.map f (J ^ (2 : ℕ)) = K ^ (2 : ℕ)
  exact (map_power_surj f hf J 2).trans (congrArg (fun I : Ideal B => I ^ (2 : ℕ)) h)

#print axioms originalTransportIdealSquare_eq_pow_two
#print axioms ringHom_map_originalTransportIdealSquare_of_map_eq
end HigherReconstruction.FiniteQuotient.Recognition
