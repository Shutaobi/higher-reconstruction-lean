import HigherReconstruction.BarVariation

noncomputable section

namespace HigherReconstruction.FixedStageAudit

open HigherReconstruction.BarTriangular

/-- The old square is for the provisional row f, NOT for f+c.
The only new assumption on c is at the one-output-letter level. -/
theorem keeps_after_layer_add
    {k A A₀ B B₀ : Type*} [Field k]
    (p : Words k A →ₗ[k] Words k A₀)
    (q : Words k B →ₐ[k] Words k B₀)
    (specified : Words k A₀ ≃ₗ[k] Words k B₀)
    (f c : List A → Letters k B)
    (kill : ∀ w, q (letter (c w)) = 0)
    (old : q.toLinearMap.comp (expand f) = specified.toLinearMap.comp p) :
    q.toLinearMap.comp (expand (fun w => f w + c w)) =
      specified.toLinearMap.comp p := by
  classical
  refine Eq.trans ?_ old
  have block (w : List A) :
      q (letter (f w + c w)) = q (letter (f w)) := by
    simp only [map_add, kill, add_zero]
  have prodParts (t : List (List A)) :
      q ((t.map (letter ∘ (fun w => f w + c w))).prod) =
      q ((t.map (letter ∘ f)).prod) := by
    induction t with
    | nil => rfl
    | cons w t ih =>
      simp only [List.map_cons, List.prod_cons, Function.comp_apply, map_mul,
        block, ih]
  have sumParts (s : List (List (List A))) :
      q ((s.map (fun t => (t.map (letter ∘ (fun w => f w + c w))).prod)).sum) =
      q ((s.map (fun t => (t.map (letter ∘ f)).prod)).sum) := by
    induction s with
    | nil => rfl
    | cons t s ih =>
      simp only [List.map_cons, List.sum_cons, map_add, prodParts, ih]
  let L := q.toLinearMap.comp (expand (fun w => f w + c w))
  let R := q.toLinearMap.comp (expand f)
  change L = R
  have hw (w : List A) : L (word w) = R (word w) := by
    change q (expand (fun w => f w + c w) (word w)) = q (expand f (word w))
    simpa only [expand_word] using sumParts (cuts w)
  apply Finsupp.lhom_ext
  intro i r
  have hs : (MonoidAlgebra.single i r : Words k A) =
      r • word (FreeMonoid.toList i) := by
    unfold word
    have he : FreeMonoid.ofList (FreeMonoid.toList i) = i := rfl
    rw [he, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  change L (MonoidAlgebra.single i r) = R (MonoidAlgebra.single i r)
  rw [hs, map_smul, map_smul, hw]

#print axioms keeps_after_layer_add
end HigherReconstruction.FixedStageAudit
end

noncomputable section
namespace HigherReconstruction.FixedStageAudit
open HigherReconstruction.BarTriangular

/-- If every coefficient of c lies at the new degree, its one-letter
image is killed by any target word quotient killing that basis degree. -/
theorem kill_of_new_layer_support
    {k A B B₀ : Type*} [Field k]
    (q : Words k B →ₐ[k] Words k B₀) (grade : B → ℤ) (newDegree : ℤ)
    (qnew : ∀ b, grade b = newDegree → q (word [b]) = 0)
    (c : List A → Letters k B)
    (values : ∀ w b, b ∈ (c w).support → grade b = newDegree) :
    ∀ w, q (letter (c w)) = 0 := by
  classical
  intro w
  let L : Letters k B →ₗ[k] Words k B₀ := q.toLinearMap.comp letter
  change L (c w) = 0
  calc
    L (c w) = L ((c w).sum fun b r => Finsupp.single b r) :=
      congrArg L (Finsupp.sum_single (c w)).symm
    _ = (c w).sum (fun b r => L (Finsupp.single b r)) := by
      rw [map_finsuppSum]
    _ = 0 := by
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro b hb
      change q.toLinearMap (letter (Finsupp.single b ((c w) b))) = 0
      rw [letter_single, map_smul]
      have hz : q.toLinearMap (word [b]) = 0 := qnew b (values w b hb)
      rw [hz, smul_zero]

#print axioms kill_of_new_layer_support
end HigherReconstruction.FixedStageAudit
end
