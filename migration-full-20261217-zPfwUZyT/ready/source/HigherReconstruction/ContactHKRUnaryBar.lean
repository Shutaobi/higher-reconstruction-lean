import HigherReconstruction.OddRoofNorm

/-! Arity bookkeeping of the actual unrestricted suspended cochains.
The support restriction comes from real cuts, including empty blocks. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open Finsupp
variable {k A : Type*} [Field k]

def Supported (n : ℕ) (f : Co k A) : Prop := ∀ w, w.length ≠ n → f w = 0

theorem one_brace_arity (g : A → ℤ) {a b : ℕ} {f h : Co k A}
    (fS : Supported a f) (hS : Supported b h) (q : ℤ) (w : List A)
    (hw : w.length+1 ≠ a+b) : brace g f [(q,h)] w = 0 := by
  simp only [brace,aux]
  apply sum_vanish
  rintro ⟨l,m,r⟩ hc
  by_cases hm : m.length = b
  · apply smul_eq_zero_of_right
    apply linear_vanish
    intro z
    apply fS
    intro hf
    have hc' := congrArg List.length (cuts_eq hc)
    simp only [List.length_append,List.length_cons] at hc' hf
    omega
  · rw [hS _ hm,map_zero,smul_zero]

#print axioms one_brace_arity
end HigherReconstruction.ContactFormal.HKR
