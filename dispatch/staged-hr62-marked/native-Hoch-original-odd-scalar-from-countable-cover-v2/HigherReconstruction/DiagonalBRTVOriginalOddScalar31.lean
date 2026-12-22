import HigherReconstruction.HHBlockField
import HigherReconstruction.PeifferCountField

/-! The actual odd-chart scalar is already supplied by the original
field roots and the embedding property for one countable subfield.
Neither the whole original field nor the real field is embedded. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open Polynomial
universe u v
variable {k : Type u} {h : Type v} [Field k] [Field h]

theorem rootCondition_squareNegOne31 (roots : HHPrimitive.Block.RootCondition k) :
    ∃ a : k, a*a = -1 := by
  let p : Polynomial k := X^2 + 1
  have nd : p.natDegree ≠ 0 := by
    intro e
    have hp : p.coeff 2 = (1 : k) := by simp [p,coeff_X_pow,Polynomial.coeff_one]
    rw [eq_C_of_natDegree_eq_zero e] at hp
    simp at hp
  obtain ⟨a,ha⟩ := roots p nd
  have e : a*a+1 = 0 := by
    have e' : Polynomial.eval a p = 0 := ha
    simpa [p,pow_two] using e'
  refine ⟨a,?_⟩
  calc
    a*a = a*a+1-1 := (add_sub_cancel_right (a*a) (1:k)).symm
    _ = -1 := by rw [e,zero_sub]

theorem universal_squareNegOne31 (roots : HHPrimitive.Block.RootCondition k)
    (emb : Universal k h) : ∃ a : h, a*a = -1 := by
  obtain ⟨a,ha⟩ := rootCondition_squareNegOne31 roots
  obtain ⟨L,hL,haL⟩ := (Cover.value a).get
  obtain ⟨φ⟩ := emb L hL
  let b : L := ⟨a,haL⟩
  have hb : b*b = (-1 : L) := Subtype.ext ha
  exact ⟨φ b,by rw [← map_mul,hb,map_neg,map_one]⟩

#print axioms rootCondition_squareNegOne31
#print axioms universal_squareNegOne31
end HigherReconstruction.ContactDescent.Small
