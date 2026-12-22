import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Eliminate a monic linear incidence equation in one of the
two actual affine variables, leaving the other as the literal
polynomial coordinate. This is used for the regular sequence
test before imposing the OTHER first wire equation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open MvPolynomial
universe u
variable {R : Type u} [CommRing R]
variable (k : Bool) (a b : R)

def boolLinearIncidenceRel : MvPolynomial Bool R :=
  MvPolynomial.X (R := R) (Bool.not k) - (MvPolynomial.C a * MvPolynomial.X (R := R) k + MvPolynomial.C b)

abbrev BoolLinearIncidenceIdeal := Ideal.span ({boolLinearIncidenceRel k a b} : Set (MvPolynomial Bool R))
abbrev BoolLinearIncidenceQuot := MvPolynomial Bool R ⧸ BoolLinearIncidenceIdeal k a b

def boolLinearIncidenceMk : MvPolynomial Bool R →+* BoolLinearIncidenceQuot k a b :=
  Ideal.Quotient.mk (BoolLinearIncidenceIdeal k a b)

def boolLinearIncidenceEval : MvPolynomial Bool R →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j =>
    if j = k then Polynomial.X else Polynomial.C a * Polynomial.X + Polynomial.C b)

theorem boolLinearIncidenceEval_C (c : R) :
    boolLinearIncidenceEval k a b (MvPolynomial.C c) = Polynomial.C c :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem boolLinearIncidenceEval_free :
    boolLinearIncidenceEval k a b (MvPolynomial.X k) = Polynomial.X := by
  rw [boolLinearIncidenceEval, MvPolynomial.eval₂Hom_X', if_pos rfl]

theorem boolLinearIncidenceEval_dep :
    boolLinearIncidenceEval k a b (MvPolynomial.X (Bool.not k)) =
      Polynomial.C a * Polynomial.X + Polynomial.C b := by
  have h : Bool.not k ≠ k := by cases k <;> decide
  rw [boolLinearIncidenceEval, MvPolynomial.eval₂Hom_X', if_neg h]

private theorem boolLinearEval_kills :
    BoolLinearIncidenceIdeal k a b ≤ RingHom.ker (boolLinearIncidenceEval k a b) := by
  apply Ideal.span_le.mpr
  intro z hz
  rw [Set.mem_singleton_iff.mp hz]
  apply RingHom.mem_ker.mpr
  rw [boolLinearIncidenceRel, map_sub, map_add, map_mul, boolLinearIncidenceEval_C,
    boolLinearIncidenceEval_C, boolLinearIncidenceEval_dep, boolLinearIncidenceEval_free, sub_self]

def boolLinearIncidenceForward : BoolLinearIncidenceQuot k a b →+* Polynomial R :=
  Ideal.Quotient.lift (BoolLinearIncidenceIdeal k a b) (boolLinearIncidenceEval k a b)
    (fun _ h => RingHom.mem_ker.mp (boolLinearEval_kills k a b h))

theorem boolLinearIncidenceForward_mk (z : MvPolynomial Bool R) :
    boolLinearIncidenceForward k a b (boolLinearIncidenceMk k a b z) = boolLinearIncidenceEval k a b z :=
  Ideal.Quotient.lift_mk _ _ _

private def boolLinearIncidenceBack : Polynomial R →+* BoolLinearIncidenceQuot k a b :=
  Polynomial.eval₂RingHom ((boolLinearIncidenceMk k a b).comp MvPolynomial.C)
    (boolLinearIncidenceMk k a b (MvPolynomial.X k))

private theorem boolLinearIncidenceBack_C (c : R) :
    boolLinearIncidenceBack k a b (Polynomial.C c) = boolLinearIncidenceMk k a b (MvPolynomial.C c) :=
  Polynomial.eval₂_C _ _

private theorem boolLinearIncidenceBack_X :
    boolLinearIncidenceBack k a b Polynomial.X = boolLinearIncidenceMk k a b (MvPolynomial.X k) :=
  Polynomial.eval₂_X _ _

private theorem boolIncidence_mk_dep :
    boolLinearIncidenceMk k a b (MvPolynomial.X (Bool.not k)) =
      boolLinearIncidenceMk k a b (MvPolynomial.C a * MvPolynomial.X k + MvPolynomial.C b) := by
  apply sub_eq_zero.mp
  rw [← (boolLinearIncidenceMk k a b).map_sub]
  change boolLinearIncidenceMk k a b (boolLinearIncidenceRel k a b) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem boolLinearIncidence_backFwd :
    (boolLinearIncidenceBack k a b).comp (boolLinearIncidenceForward k a b) = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    change boolLinearIncidenceBack k a b
      (boolLinearIncidenceForward k a b (boolLinearIncidenceMk k a b (MvPolynomial.C c))) =
        boolLinearIncidenceMk k a b (MvPolynomial.C c)
    rw [boolLinearIncidenceForward_mk, boolLinearIncidenceEval_C, boolLinearIncidenceBack_C]
  · intro j
    change boolLinearIncidenceBack k a b
      (boolLinearIncidenceForward k a b (boolLinearIncidenceMk k a b (MvPolynomial.X j))) =
        boolLinearIncidenceMk k a b (MvPolynomial.X j)
    rw [boolLinearIncidenceForward_mk]
    by_cases h : j = k
    · rw [h, boolLinearIncidenceEval_free, boolLinearIncidenceBack_X]
    · have h' : j = Bool.not k := by cases j <;> cases k <;> simp_all
      rw [h', boolLinearIncidenceEval_dep, boolIncidence_mk_dep]
      simp only [map_add, map_mul, boolLinearIncidenceBack_C, boolLinearIncidenceBack_X]

private theorem boolLinearIncidence_fwdBack :
    (boolLinearIncidenceForward k a b).comp (boolLinearIncidenceBack k a b) = RingHom.id _ := by
  apply Polynomial.ringHom_ext
  · intro c
    change boolLinearIncidenceForward k a b (boolLinearIncidenceBack k a b (Polynomial.C c)) = Polynomial.C c
    rw [boolLinearIncidenceBack_C, boolLinearIncidenceForward_mk, boolLinearIncidenceEval_C]
  · change boolLinearIncidenceForward k a b (boolLinearIncidenceBack k a b Polynomial.X) = Polynomial.X
    rw [boolLinearIncidenceBack_X, boolLinearIncidenceForward_mk, boolLinearIncidenceEval_free]

def boolLinearIncidence_equiv : BoolLinearIncidenceQuot k a b ≃+* Polynomial R :=
  RingEquiv.ofRingHom (boolLinearIncidenceForward k a b) (boolLinearIncidenceBack k a b)
    (boolLinearIncidence_fwdBack k a b) (boolLinearIncidence_backFwd k a b)

#print axioms boolLinearIncidenceEval
#print axioms boolLinearIncidenceEval_free
#print axioms boolLinearIncidenceEval_dep
#print axioms boolLinearIncidenceForward_mk
#print axioms boolLinearIncidence_equiv
end HigherReconstruction.D5ActualAffine
end
