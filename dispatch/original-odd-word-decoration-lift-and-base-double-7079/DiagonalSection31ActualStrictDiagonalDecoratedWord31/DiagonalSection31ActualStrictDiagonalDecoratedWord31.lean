import HigherReconstruction.OddRoofDiagonal

/-! Tensor the literal slot law. The decoration is a *list* of
letters' integer degree-and-period data, not only their total degree. -/
noncomputable section
namespace HigherReconstruction.BarTriangular
variable {k A B T : Type*} [Field k]

theorem strictDiagonalDecoratedWord31 (u : Letters k A →ₗ[k] Letters k B)
    (a : A → T) (b : B → T)
    (h : ∀ i j, j ∈ (u (Finsupp.single i 1)).support → b j = a i) (w : List A) :
    diagonal u (word w) ∈ Supported k (fun v => v.map b = w.map a) := by
  induction w with
  | nil =>
    rw [word_nil,map_one]
    exact supported_word (w:=[]) rfl
  | cons i w ih =>
    have hs : letter (u (Finsupp.single i 1)) ∈ Supported k (fun v => v.map b = [a i]) := by
      apply combination_mem
      intro j hj
      exact supported_word (w:=[j]) (congrArg (fun t => [t]) (h i j hj))
    have e : diagonal u (word (i::w)) =
        letter (u (Finsupp.single i 1)) * diagonal u (word w) := by
      rw [show i::w = [i] ++ w from rfl,word_append,map_mul,diagonal_word]
      simp only [List.map_singleton,List.prod_singleton]
    rw [e]
    apply supported_mul hs ih
    intro v z hv hz
    rw [List.map_append,hv,hz]
    rfl

#print axioms strictDiagonalDecoratedWord31
end HigherReconstruction.BarTriangular
