import D5ActualCBHAffineTraceWeights
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K]

abbrev ActualCBHAffineParameterPolynomial := MvPolynomial (Option (Fin 5)) K

def actualCBHAffineTraceEquation : ActualCBHAffineParameterPolynomial K :=
  MvPolynomial.X none + actualD5FiniteTraceSum (fun j => MvPolynomial.X (some j))

def actualCBHAffineTraceIdeal : Ideal (ActualCBHAffineParameterPolynomial K) :=
  Ideal.span {actualCBHAffineTraceEquation K}

abbrev ActualCBHAffineTraceBase := ActualCBHAffineParameterPolynomial K ⧸ actualCBHAffineTraceIdeal K

def actualCBHTraceClass : ActualCBHAffineParameterPolynomial K →+* ActualCBHAffineTraceBase K :=
  Ideal.Quotient.mk _

def actualCBHTraceSimplificationCoefficient (v : Option (Fin 5)) : OriginalParameters K :=
  match v with
  | none => -actualD5FiniteTraceSum MvPolynomial.X
  | some j => MvPolynomial.X j

def actualCBHTraceSimplification : ActualCBHAffineParameterPolynomial K →+* OriginalParameters K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (actualCBHTraceSimplificationCoefficient K)

theorem actualCBHTraceSimplification_X (v : Option (Fin 5)) :
    actualCBHTraceSimplification K (MvPolynomial.X v) = actualCBHTraceSimplificationCoefficient K v :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem actualCBHTraceSimplification_C (a : K) :
    actualCBHTraceSimplification K (MvPolynomial.C a) = MvPolynomial.C a :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem actualCBHTraceSimplification_killsEquation :
    actualCBHTraceSimplification K (actualCBHAffineTraceEquation K) = 0 := by
  rw [actualCBHAffineTraceEquation, map_add, actualD5FiniteTraceSum_map, actualCBHTraceSimplification_X]
  have read : actualCBHTraceSimplification K ∘ (fun j : Fin 5 => MvPolynomial.X (some j)) = MvPolynomial.X :=
    funext (fun j => actualCBHTraceSimplification_X K (some j))
  rw [read]
  exact neg_add_cancel _

def actualCBHTraceEliminate : ActualCBHAffineTraceBase K →+* OriginalParameters K :=
  Ideal.Quotient.lift (actualCBHAffineTraceIdeal K) (actualCBHTraceSimplification K) (by
    have h : actualCBHAffineTraceIdeal K ≤ RingHom.ker (actualCBHTraceSimplification K) := by
      apply Ideal.span_le.mpr
      intro t ht
      rcases Set.mem_singleton_iff.mp ht with rfl
      exact RingHom.mem_ker.mpr (actualCBHTraceSimplification_killsEquation K)
    exact fun x hx => RingHom.mem_ker.mp (h hx))

theorem actualCBHTraceEliminate_class (r : ActualCBHAffineParameterPolynomial K) :
    actualCBHTraceEliminate K (actualCBHTraceClass K r) = actualCBHTraceSimplification K r := rfl

#print axioms actualCBHTraceSimplification_killsEquation
#print axioms actualCBHTraceEliminate_class
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
