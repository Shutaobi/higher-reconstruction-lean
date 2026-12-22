import D5GeoActualCartanFibrePolynomial
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The actual affine hypersurface quotient and its K-rational evaluation.
The kernel in this quotient is the maximal ideal at the given point. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u
variable {K : Type u} [Field K]

abbrev ActualCartanFibreIdeal (b : Vec K) : Ideal (MvPolynomial (Fin 3) K) :=
  Ideal.span {ActualCartanFibrePolynomial b}

abbrev ActualCartanFibreRing (b : Vec K) : Type u :=
  MvPolynomial (Fin 3) K ⧸ ActualCartanFibreIdeal b

def actualCartanFibrePointRead (b : Vec K) (x y z : K)
    (h : MvPolynomial.eval (actualCartanFibrePoint x y z) (ActualCartanFibrePolynomial b) = 0) :
    ActualCartanFibreRing b →+* K := by
  refine Ideal.Quotient.lift _ (MvPolynomial.eval (actualCartanFibrePoint x y z)) ?_
  have hle : ActualCartanFibreIdeal b ≤ RingHom.ker (MvPolynomial.eval (actualCartanFibrePoint x y z)) := by
    apply Ideal.span_le.2
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst a
    exact RingHom.mem_ker.mpr h
  intro a ha
  exact RingHom.mem_ker.mp (hle ha)

theorem actualCartanFibrePointRead_mk (b : Vec K) (x y z : K)
    (h : MvPolynomial.eval (actualCartanFibrePoint x y z) (ActualCartanFibrePolynomial b) = 0)
    (a : MvPolynomial (Fin 3) K) :
    actualCartanFibrePointRead b x y z h (Ideal.Quotient.mk (ActualCartanFibreIdeal b) a) =
      MvPolynomial.eval (actualCartanFibrePoint x y z) a := rfl

theorem actualCartanFibrePointRead_surjective (b : Vec K) (x y z : K)
    (h : MvPolynomial.eval (actualCartanFibrePoint x y z) (ActualCartanFibrePolynomial b) = 0) :
    Function.Surjective (actualCartanFibrePointRead b x y z h) := by
  intro a
  refine ⟨Ideal.Quotient.mk (ActualCartanFibreIdeal b) (MvPolynomial.C a), ?_⟩
  rw [actualCartanFibrePointRead_mk, MvPolynomial.eval_C]

theorem actualCartanFibrePointRead_ker_isMaximal (b : Vec K) (x y z : K)
    (h : MvPolynomial.eval (actualCartanFibrePoint x y z) (ActualCartanFibrePolynomial b) = 0) :
    (RingHom.ker (actualCartanFibrePointRead b x y z h)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (actualCartanFibrePointRead_surjective b x y z h)

#print axioms actualCartanFibrePointRead_mk
#print axioms actualCartanFibrePointRead_surjective
#print axioms actualCartanFibrePointRead_ker_isMaximal
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
