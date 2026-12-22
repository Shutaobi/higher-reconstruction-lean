import HigherReconstruction.HR67GZOriginalLengthCoordinateReindex
import HigherReconstruction.HR67GZOriginalNativeLengthProduct

/-! Each output coefficient of the same native product is the finite
convolution of the literal length products of the reindexed inputs. The
suffix begins at the exact terminal vertex of the chosen prefix cut. -/

noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedQuotient CompletedGinzburg
open CompletedPathProduct (sumCuts sumCuts_add sumCuts_zero sumCuts_congr)
open scoped Classical BigOperators

universe u v
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

theorem originalLengthZeroExtend_coordinates_eval (n : ℕ)
    (x : q.Path → k) (p : q.Path) :
    originalLengthZeroExtend q n (originalLengthCoordinates q x n) p =
      if p.arrows.length = n then x p else 0 := by
  by_cases hp : p.arrows.length = n
  · simp only [originalLengthZeroExtend, dif_pos hp, if_pos hp, originalLengthCoordinates_eval]
  · simp only [originalLengthZeroExtend, dif_neg hp, if_neg hp]

private theorem originalLengthZeroExtend_coordinates_full
    (n : ℕ) (x : q.Path → k) (i : I) (v : List J) :
    full q (originalLengthZeroExtend q n (originalLengthCoordinates q x n)) i v =
      if v.length = n then full q x i v else 0 := by
  by_cases hv : q.Composable i v
  · simpa only [full, dif_pos hv] using
      originalLengthZeroExtend_coordinates_eval q n x (⟨i, v, hv⟩ : q.Path)
  · simp only [full, dif_neg hv, ite_self]

private theorem originalLengthCuts_sum_exchange {A K : Type u} {T : Type v} [AddCommMonoid K]
    (s : Finset T) (f : T → List A → List A → K) (v : List A) :
    sumCuts (fun l r => ∑ t ∈ s, f t l r) v = ∑ t ∈ s, sumCuts (f t) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, sumCuts_zero]
  | @insert t s ht ih =>
      simp only [Finset.sum_insert ht, sumCuts_add, ih]

theorem originalProd_by_word_length (x y : q.Path → k) (p : q.Path) :
    Literal.prod x y p =
      ∑ d ∈ Finset.antidiagonal p.arrows.length,
        originalLengthZeroExtend q (d.1 + d.2)
          (originalNativeLengthProduct q
            (originalLengthCoordinates q x d.1) (originalLengthCoordinates q y d.2)) p := by
  simp only [originalLengthZeroExtend_product]
  change sumCuts (fun l r => full q x p.start l *
    full q y (finish q p.start l) r) p.arrows =
    ∑ d ∈ Finset.antidiagonal p.arrows.length,
      sumCuts (fun l r =>
        full q (originalLengthZeroExtend q d.1 (originalLengthCoordinates q x d.1)) p.start l *
        full q (originalLengthZeroExtend q d.2 (originalLengthCoordinates q y d.2))
          (finish q p.start l) r) p.arrows
  refine Eq.trans ?_ (originalLengthCuts_sum_exchange (A:=J) (K:=k) (T:=ℕ × ℕ)
    (Finset.antidiagonal p.arrows.length)
    (fun d l r =>
      full q (originalLengthZeroExtend q d.1 (originalLengthCoordinates q x d.1)) p.start l *
      full q (originalLengthZeroExtend q d.2 (originalLengthCoordinates q y d.2))
        (finish q p.start l) r) p.arrows)
  apply sumCuts_congr
  intro l r h
  have hlr : l.length + r.length = p.arrows.length := by
    rw [← List.length_append, h]
  rw [Finset.sum_eq_single_of_mem (l.length, r.length) (Finset.mem_antidiagonal.mpr hlr)]
  · simp only [originalLengthZeroExtend_coordinates_full, if_pos rfl]
  · rintro ⟨i, j⟩ _ hne
    by_cases hi : l.length = i
    · have hj : r.length ≠ j := fun hj => hne (Prod.ext hi.symm hj.symm)
      simp only [originalLengthZeroExtend_coordinates_full, if_neg hj, mul_zero]
    · simp only [originalLengthZeroExtend_coordinates_full, if_neg hi, zero_mul]

/-- Read the same finite convolution directly in one indexed output row. -/
theorem originalLengthCoordinates_prod_eval (x y : q.Path → k) (n : ℕ)
    (p : {p : q.Path // p.arrows.length = n}) :
    originalLengthCoordinates q (Literal.prod x y) n p =
      ∑ d ∈ Finset.antidiagonal n,
        originalLengthZeroExtend q (d.1 + d.2)
          (originalNativeLengthProduct q
            (originalLengthCoordinates q x d.1) (originalLengthCoordinates q y d.2)) p.val := by
  obtain ⟨p, hp⟩ := p
  subst n
  exact originalProd_by_word_length q x y p

#print axioms originalLengthZeroExtend_coordinates_eval
#print axioms originalProd_by_word_length
#print axioms originalLengthCoordinates_prod_eval
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
