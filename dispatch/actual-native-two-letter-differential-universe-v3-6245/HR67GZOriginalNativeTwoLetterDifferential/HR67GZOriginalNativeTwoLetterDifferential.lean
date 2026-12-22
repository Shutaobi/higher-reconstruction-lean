import HigherReconstruction.GZLiteralAmbient

/-! On the same original uncut coefficient algebra, differentiate a
composable two-letter word. The product has length two, but the two
differential terms stay in the full path array: a reverse generator need
not have a length-homogeneous circular derivative. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open CompletedPathProduct (wordDegree)
open scoped Classical
variable {k J : Type} [Field k] {q : GradedQuiver (Option Unit) J}

theorem originalNativeLetterParity (a : Letter (Option Unit) J) :
    Discrete.parity k (-(wordDegree (gamma q) [a] : ℤ)) =
      (match a with
      | .inl (.inl _) => (1 : k)
      | .inl (.inr _) => -1
      | .inr _ => 1) := by
  rcases a with ((a | a) | i)
  · change (-1 : k) ^ (0 : ℕ) = 1
    exact pow_zero _
  · change (-1 : k) ^ (1 : ℕ) = -1
    exact pow_one _
  · change (-1 : k) ^ (2 : ℕ) = 1
    rw [pow_two, neg_mul_neg, one_mul]

theorem originalNativeTwoLetter_d (E : CoefficientDifferential (k:=k) (gamma q))
    (a b : Letter (Option Unit) J) (h : (gamma q).dst a = (gamma q).src b) :
    E.d (atom ((gamma q).src a) [a,b]) =
      prod (E.d (atom ((gamma q).src a) [a])) (atom ((gamma q).src b) [b]) +
        Discrete.parity k (-(wordDegree (gamma q) [a] : ℤ)) •
          prod (atom ((gamma q).src a) [a]) (E.d (atom ((gamma q).src b) [b])) := by
  have hc : (gamma q).Composable ((gamma q).src a) [a,b] := ⟨rfl,h.symm,trivial⟩
  have hp : prod (atom (k:=k) (q:=gamma q) ((gamma q).src a) [a])
      (atom ((gamma q).src b) [b]) = atom ((gamma q).src a) [a,b] := by
    rw [← h]
    exact atom_cons _ _ _ hc
  rw [← hp, E.leibniz,
    signed_homogeneous (atom_grade (k:=k) (q:=gamma q) ((gamma q).src a) [a])]
  change prod (E.d (atom ((gamma q).src a) [a])) (atom ((gamma q).src b) [b]) +
    coeffMultiply (q:=gamma q) (Discrete.parity k (-(wordDegree (gamma q) [a] : ℤ)) •
      atom ((gamma q).src a) [a]) (E.d (atom ((gamma q).src b) [b])) = _
  rw [map_smul]
  rfl

theorem originalNativePCTwoLetter_d_read
    (E : CoefficientDifferential (k:=k) (gamma q))
    (a b : Letter (Option Unit) J) (h : (gamma q).dst a = (gamma q).src b)
    (p : (gamma q).Path) :
    (E.differential.pathChart (none : Option Unit)).values
        (((E.differential.pc (none : Option Unit)).space.data.pc.d)
          ((E.differential.pathChart (none : Option Unit)).single ((gamma q).src a) [a,b])) p =
      (prod (E.d (atom ((gamma q).src a) [a])) (atom ((gamma q).src b) [b]) +
        Discrete.parity k (-(wordDegree (gamma q) [a] : ℤ)) •
          prod (atom ((gamma q).src a) [a]) (E.d (atom ((gamma q).src b) [b]))) p := by
  have hw : chart.values
      ((E.differential.pathChart (none : Option Unit)).single ((gamma q).src a) [a,b]) =
      atom (k:=k) (q:=gamma q) ((gamma q).src a) [a,b] := by
    change (E.differential.pathChart (none : Option Unit)).values
      ((E.differential.pathChart (none : Option Unit)).single ((gamma q).src a) [a,b]) = _
    rw [PathChart.single, LinearEquiv.apply_symm_apply]
    all_goals
      funext z
      by_cases hz : z.start = (gamma q).src a ∧ z.arrows = [a,b]
      · simp [atom, hz]
      · simp [atom, hz]
  rw [E.read_d, hw]
  exact congrFun (originalNativeTwoLetter_d E a b h) p

#print axioms originalNativeLetterParity
#print axioms originalNativeTwoLetter_d
#print axioms originalNativePCTwoLetter_d_read
end HigherReconstruction.PCDual.GZ.Literal
end
