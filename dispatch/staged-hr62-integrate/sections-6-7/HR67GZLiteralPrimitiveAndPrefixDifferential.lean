import HigherReconstruction.GZSandwichBoundaryWord

/-! For the literal complete path arrays, a single-letter left factor
can contribute to a word coefficient only at its actual first-letter
cut. A degree-zero primitive vertex mask commutes with the very same
coefficient differential, including below any finite cut. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal

open CompletedGinzburg CompletedQuotient
open CompletedPathProduct (sumCuts sumCuts_only_first wordDegree)
open scoped Classical

universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

theorem originalLiteralPrefix_atom_coeff
    (x : q.Path → k) (a b : J) (i : I) (w : List J)
    (hw : q.Composable i (b :: w)) :
    prod (atom (q.src a) [a]) x (⟨i, b :: w, hw⟩ : q.Path) =
      if a = b then x ⟨q.dst b, w, hw.2⟩ else 0 := by
  have ha : q.Composable (q.src a) [a] := ⟨rfl,trivial⟩
  unfold prod CompletedPathProduct.mul
  change sumCuts (fun l t => full q (atom (k:=k) (q.src a) [a]) i l *
    full q x (finish q i l) t) (b :: w) = _
  rw [sumCuts, sumCuts_only_first]
  · have h0 : full q (atom (k:=k) (q.src a) [a]) i [] = 0 := by
      rw [atom_full _ _ ha]
      simp
    rw [h0, zero_mul, zero_add]
    change full q (atom (k:=k) (q.src a) [a]) i [b] *
      full q x (q.dst b) w = _
    rw [atom_full _ _ ha]
    by_cases hab : a = b
    · subst b
      have hi : q.src a = i := hw.1
      subst i
      rw [if_pos (show q.src a = q.src a ∧ [a] = [a] from ⟨rfl,rfl⟩),
        one_mul, if_pos rfl]
      exact dif_pos hw.2
    · simp [hab, Ne.symm hab]
  · intro l t hl
    change full q (atom (k:=k) (q.src a) [a]) i (b :: l) *
      full q x (finish q i (b :: l)) t = 0
    have hn : b :: l ≠ [a] := fun he => hl (List.cons.inj he).2
    rw [atom_full _ _ ha, if_neg (fun hh => hn hh.2), zero_mul]

theorem originalDegreeZeroAtom_left_d (E : CoefficientDifferential (k:=k) q)
    (i : I) (s : List J) (h : wordDegree q s = 0) (x : q.Path → k) :
    E.d (prod (atom i s) x) = prod (atom i s) (E.d x) := by
  have hx : homogeneous 0 (atom (k:=k) (q:=q) i s) := by
    have h' := atom_grade (k:=k) (q:=q) i s
    rw [h] at h'
    exact h'
  rw [E.leibniz, generator_zero E i s h, signed_zero hx]
  have h0 : prod (0 : q.Path → k) x = 0 :=
    LinearMap.congr_fun ((coeffMultiply (k:=k) (q:=q)).map_zero) x
  rw [h0, zero_add]

theorem originalPrimitiveVertexMask_d (E : CoefficientDifferential (k:=k) q)
    (i j : I) (x : q.Path → k) :
    E.d (prod (atom i []) (prod x (atom j []))) =
      prod (atom i []) (prod (E.d x) (atom j [])) := by
  rw [originalDegreeZeroAtom_left_d E i [] rfl, E.leibniz, generator_zero E j [] rfl]
  have h0 : prod (signed x) (0 : q.Path → k) = 0 :=
    (coeffMultiply (q:=q) (signed x)).map_zero
  rw [h0, add_zero]

#print axioms originalLiteralPrefix_atom_coeff
#print axioms originalDegreeZeroAtom_left_d
#print axioms originalPrimitiveVertexMask_d
end HigherReconstruction.PCDual.GZ.Literal
end
