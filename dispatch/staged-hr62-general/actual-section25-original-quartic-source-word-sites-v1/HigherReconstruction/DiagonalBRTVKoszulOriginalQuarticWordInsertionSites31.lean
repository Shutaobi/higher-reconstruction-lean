import HigherReconstruction.DiagonalBRTVKoszulOriginalTripleCuts31

/-! Enumerate all original insertion sites in a four-letter word.
Only the four unary sites vanish from this read; the length-four
source term is retained alongside all five proper insertions. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarCoderivation
open scoped Classical
variable {k B : Type} [Field k]

theorem originalInsertionFour_nonunary31 (g : B → ℤ) (m : Ops k B)
    (unary : ∀ a, m [a] = 0) (a d e f : B) :
    insertionBar g m (word [a,d,e,f]) =
      insertAt g m ([],[a,d],[e,f]) +
        (insertAt g m ([],[a,d,e],[f]) +
          (insertAt g m ([],[a,d,e,f],[]) +
            (insertAt g m ([a],[d,e],[f]) +
              (insertAt g m ([a],[d,e,f],[]) + insertAt g m ([a,d],[e,f],[]))))) := by
  have hs : insertionSites [a,d,e,f] =
      [([],[a],[d,e,f]),([],[a,d],[e,f]),([],[a,d,e],[f]),([],[a,d,e,f],[]),
        ([a],[d],[e,f]),([a],[d,e],[f]),([a],[d,e,f],[]),
        ([a,d],[e],[f]),([a,d],[e,f],[]),([a,d,e],[f],[])] := rfl
  have h₁ (l : List B) (x : B) (r : List B) :
      insertAt g m (l,[x],r) = 0 := by
    simp [insertAt,unary]
  simp only [insertionBar_word,hs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,h₁,
    zero_add,add_zero]

#print axioms originalInsertionFour_nonunary31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
