import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Keep instances for the noncommutative quotient opaque to type-class search. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
namespace MF
universe u
variable {A : Type u} [Ring A]

def modIdeal (J : Ideal A) := A ⧸ J

instance modRing (J : Ideal A) [J.IsTwoSided] : Ring (modIdeal J) :=
  inferInstanceAs (Ring (A ⧸ J))
instance modAlg (K : Type u) [Field K] [Algebra K A] (J : Ideal A) [J.IsTwoSided] :
    Algebra K (modIdeal J) := inferInstanceAs (Algebra K (A ⧸ J))

def projection (K : Type u) [Field K] [Algebra K A] (J : Ideal A) [J.IsTwoSided] :
    A →ₐ[K] modIdeal J := Ideal.Quotient.mkₐ K J

theorem projection_zero (K : Type u) [Field K] [Algebra K A] (J : Ideal A) [J.IsTwoSided]
    (a : A) : projection K J a = 0 ↔ a ∈ J := Ideal.Quotient.eq_zero_iff_mem

theorem projection_onto (K : Type u) [Field K] [Algebra K A] (J : Ideal A) [J.IsTwoSided] :
    Function.Surjective (projection K J) := Ideal.Quotient.mkₐ_surjective K J

end MF
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
