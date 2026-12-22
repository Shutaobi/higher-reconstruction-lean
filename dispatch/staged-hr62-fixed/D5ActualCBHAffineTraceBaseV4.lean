import D5ActualOriginalKMExtendedMoment
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! The literal affine D5 CBH parameter space: the extending
coordinate is included and the single relation uses the true
highest-root dimensions, with no implicit normalization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase
open scoped BigOperators
universe u v

def actualD5FiniteTraceSum {R : Type u} [CommRing R] (z : Fin 5 → R) : R :=
  z 0 + 2*z 1 + 2*z 2 + z 3 + z 4

theorem actualD5FiniteTraceSum_map {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (z : Fin 5 → R) :
    f (actualD5FiniteTraceSum z) = actualD5FiniteTraceSum (f ∘ z) := by
  simp only [actualD5FiniteTraceSum, Function.comp_apply, map_add, map_mul, map_ofNat]

theorem actualD5FiniteTraceSum_highestRoot {R : Type u} [CommRing R] (z : Fin 5 → R) :
    actualD5FiniteTraceSum z = ∑ j : Fin 5, (Simples.θ j : R)*z j := by
  have h0 : Simples.θ 0 = 1 := rfl
  have h1 : Simples.θ 1 = 2 := rfl
  have h2 : Simples.θ 2 = 2 := rfl
  have h3 : Simples.θ 3 = 1 := rfl
  have h4 : Simples.θ 4 = 1 := rfl
  rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]
  simp [actualD5FiniteTraceSum]

theorem actualD5AffineMoment_traceExpanded {R : Type u} [CommRing R] (b : Weyl.Vec R) :
    actualD5AffineMoment b none + actualD5FiniteTraceSum (fun j => actualD5AffineMoment b (some j)) = 0 := by
  change -(b 0+b 1) + ((b 0-b 1)+2*(b 1-b 2)+2*(b 2-b 3)+(b 3-b 4)+(b 3+b 4)) = 0
  ring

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

#print axioms actualD5FiniteTraceSum_highestRoot
#print axioms actualD5AffineMoment_traceExpanded
#print axioms actualCBHTraceSimplification_killsEquation
#print axioms actualCBHTraceEliminate_class
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
