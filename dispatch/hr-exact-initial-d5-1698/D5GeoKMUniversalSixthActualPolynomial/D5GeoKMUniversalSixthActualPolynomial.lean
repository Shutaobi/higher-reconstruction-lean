import D5GeoKMW4UniversalRatioGeneration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-! Actual universal reversed first K–M chart, before pulling back to
the native completed equation. The ordered b variables retain the given
Cartan labels. This leaf constructs the literal polynomial coefficients
and the relation with P_u; it does not assert a global graph closure. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

/-- Ordered roots and the literal old u=1 variables V,Ẑ. -/
inductive OldUParam
  | v | z | root (j : Fin 5)
  deriving DecidableEq

abbrev OldUBase := MvPolynomial OldUParam K

def oldUV : OldUBase K := MvPolynomial.X .v
def oldUZ : OldUBase K := MvPolynomial.X .z
def oldURoot (j : Fin 5) : OldUBase K := MvPolynomial.X (.root j)

def oldUSigma (n : ℕ) : OldUBase K :=
  ∑ J ∈ (Finset.univ : Finset (Fin 5)).powersetCard n, ∏ j ∈ J, oldURoot K j

def oldUH : OldUBase K := 1 + oldUV K ^ 2 * oldUZ K

def oldUP : OldUBase K := oldUZ K ^ 2 - oldUSigma K 2 * oldUZ K + oldUSigma K 4

def oldUQ : OldUBase K :=
  oldUSigma K 1 * oldUZ K ^ 2 - oldUSigma K 3 * oldUZ K + oldUSigma K 5

def oldULambda (j : Fin 5) : OldUBase K := 1 + oldURoot K j * oldUV K

def oldUPu : OldUBase K := ∏ j : Fin 5, oldULambda K j

/-- The regular cleared V³G in X' = B + 2G. -/
def oldUGCleared : OldUBase K :=
  (1 + oldUSigma K 1 * oldUV K) * (oldUV K ^ 2 * oldUZ K - 1) -
    oldUSigma K 2 * oldUV K ^ 2 - oldUSigma K 3 * oldUV K ^ 3

private theorem oldUSigma_expand_1 :
    oldUSigma K 1 = oldURoot K 0 +
      oldURoot K 1 +
      oldURoot K 2 +
      oldURoot K 3 +
      oldURoot K 4 := by
  have h : (Finset.univ : Finset (Fin 5)).powersetCard 1 =
      { { 0 }, { 1 }, { 2 }, { 3 }, { 4 } } := by decide
  rw [oldUSigma, h]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.prod_singleton] <;> ring

private theorem oldUSigma_expand_2 :
    oldUSigma K 2 = oldURoot K 0 * oldURoot K 1 +
      oldURoot K 0 * oldURoot K 2 +
      oldURoot K 0 * oldURoot K 3 +
      oldURoot K 0 * oldURoot K 4 +
      oldURoot K 1 * oldURoot K 2 +
      oldURoot K 1 * oldURoot K 3 +
      oldURoot K 1 * oldURoot K 4 +
      oldURoot K 2 * oldURoot K 3 +
      oldURoot K 2 * oldURoot K 4 +
      oldURoot K 3 * oldURoot K 4 := by
  have h : (Finset.univ : Finset (Fin 5)).powersetCard 2 =
      { { 0, 1 }, { 0, 2 }, { 0, 3 }, { 0, 4 }, { 1, 2 }, { 1, 3 }, { 1, 4 }, { 2, 3 }, { 2, 4 }, { 3, 4 } } := by decide
  rw [oldUSigma, h]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.prod_insert, Finset.prod_singleton] <;> ring

private theorem oldUSigma_expand_3 :
    oldUSigma K 3 = oldURoot K 0 * oldURoot K 1 * oldURoot K 2 +
      oldURoot K 0 * oldURoot K 1 * oldURoot K 3 +
      oldURoot K 0 * oldURoot K 1 * oldURoot K 4 +
      oldURoot K 0 * oldURoot K 2 * oldURoot K 3 +
      oldURoot K 0 * oldURoot K 2 * oldURoot K 4 +
      oldURoot K 0 * oldURoot K 3 * oldURoot K 4 +
      oldURoot K 1 * oldURoot K 2 * oldURoot K 3 +
      oldURoot K 1 * oldURoot K 2 * oldURoot K 4 +
      oldURoot K 1 * oldURoot K 3 * oldURoot K 4 +
      oldURoot K 2 * oldURoot K 3 * oldURoot K 4 := by
  have h : (Finset.univ : Finset (Fin 5)).powersetCard 3 =
      { { 0, 1, 2 }, { 0, 1, 3 }, { 0, 1, 4 }, { 0, 2, 3 }, { 0, 2, 4 }, { 0, 3, 4 }, { 1, 2, 3 }, { 1, 2, 4 }, { 1, 3, 4 }, { 2, 3, 4 } } := by decide
  rw [oldUSigma, h]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.prod_insert, Finset.prod_singleton] <;> ring

private theorem oldUSigma_expand_4 :
    oldUSigma K 4 = oldURoot K 0 * oldURoot K 1 * oldURoot K 2 * oldURoot K 3 +
      oldURoot K 0 * oldURoot K 1 * oldURoot K 2 * oldURoot K 4 +
      oldURoot K 0 * oldURoot K 1 * oldURoot K 3 * oldURoot K 4 +
      oldURoot K 0 * oldURoot K 2 * oldURoot K 3 * oldURoot K 4 +
      oldURoot K 1 * oldURoot K 2 * oldURoot K 3 * oldURoot K 4 := by
  have h : (Finset.univ : Finset (Fin 5)).powersetCard 4 =
      { { 0, 1, 2, 3 }, { 0, 1, 2, 4 }, { 0, 1, 3, 4 }, { 0, 2, 3, 4 }, { 1, 2, 3, 4 } } := by decide
  rw [oldUSigma, h]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.prod_insert, Finset.prod_singleton] <;> ring

private theorem oldUSigma_expand_5 :
    oldUSigma K 5 = oldURoot K 0 * oldURoot K 1 * oldURoot K 2 * oldURoot K 3 * oldURoot K 4 := by
  have h : (Finset.univ : Finset (Fin 5)).powersetCard 5 =
      { { 0, 1, 2, 3, 4 } } := by decide
  rw [oldUSigma, h]
  simp (disch := decide) only [Finset.sum_singleton, Finset.prod_insert, Finset.prod_singleton] <;> ring

theorem oldUPu_expansion :
    oldUPu K = 1 + oldUSigma K 1 * oldUV K + oldUSigma K 2 * oldUV K ^ 2 +
      oldUSigma K 3 * oldUV K ^ 3 + oldUSigma K 4 * oldUV K ^ 4 +
      oldUSigma K 5 * oldUV K ^ 5 := by
  rw [oldUPu, Fin.prod_univ_five]
  simp only [oldULambda, oldUSigma_expand_1, oldUSigma_expand_2, oldUSigma_expand_3,
    oldUSigma_expand_4, oldUSigma_expand_5]
  ring

theorem oldUH_cleared_polynomial :
    oldUH K * (2 * oldUGCleared K) + 2 * oldUPu K =
      2 * oldUV K ^ 4 * (oldUP K + oldUV K * oldUQ K) := by
  rw [oldUPu_expansion]
  unfold oldUH oldUGCleared oldUP oldUQ
  ring

#print axioms oldUPu_expansion
#print axioms oldUH_cleared_polynomial

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
