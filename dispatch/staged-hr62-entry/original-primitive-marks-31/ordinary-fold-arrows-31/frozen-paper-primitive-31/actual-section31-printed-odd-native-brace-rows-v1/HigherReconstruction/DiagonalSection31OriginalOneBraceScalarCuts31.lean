import HigherReconstruction.OddRoofBrace

/-! The coefficient at one output letter of the original one-term
suspended brace, on its actual ordered `allCuts` list and the actual
finite support of each inner output. No arity cap is used. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension
open scoped BigOperators
variable {k A : Type*} [Field k]

theorem originalOneBraceScalarCuts31 (g : A → ℤ) (q : ℤ) (f h : Co k A)
    (w : List A) (y : A) :
    (brace g f [(q,h)] w) y =
      ((allCuts w).map fun a =>
        koszulSign k (q*degree g a.1) *
          (∑ z ∈ (h a.2.1).support, (h a.2.1) z * f (a.1 ++ z::a.2.2) y)).sum := by
  have readSum (v : List (Letters k A)) : v.sum y = (v.map (fun x => x y)).sum := by
    induction v with
    | nil => rfl
    | cons x v ih =>
      rw [List.sum_cons,Finsupp.add_apply,List.map_cons,List.sum_cons,ih]
  simp only [brace,aux,zero_add]
  rw [readSum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,b,r⟩ _
  simp only [Function.comp_apply,Finsupp.linearCombination_apply,Finsupp.sum,
    Finsupp.smul_apply,smul_eq_mul,Finsupp.finset_sum_apply]

#print axioms originalOneBraceScalarCuts31
end HigherReconstruction.OddRoof.Taylor
