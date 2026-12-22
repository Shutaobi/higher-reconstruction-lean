import HigherReconstruction.GJPolynomial
import HigherReconstruction.GJWords

/-!
# Multiplication in Moser's weight-one completion is literal word convolution
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

open Finset

theorem convolution_value {P Q : Series k J} (hp : Valid P) (hq : Valid Q) (w : List J) :
    readList k J (times P Q) w =
    sumCuts (fun l t => readList k J P l * readList k J Q t) w := by
  change times P Q w.length w = _
  rw [times,Finsupp.finset_sum_apply]
  simp only [cat_value]
  refine (sum_finite (k:=k) (J:=J) (antidiagonal w.length)
      (fun i l t => P i.1 l * Q i.2 t) w).trans ?_
  apply sumCuts_congr
  intro l t he
  have hl : l.length + t.length = w.length := List.length_append.symm.trans (congrArg List.length he)
  rw [Finset.sum_eq_single_of_mem (l.length,t.length) (Finset.mem_antidiagonal.mpr hl)]
  · rfl
  · rintro ⟨a,b⟩ _ hne
    by_cases ha : l.length = a
    · have hb : wt (order J) t ≠ b := by
        rw [weightLength]
        intro hb
        exact hne (Prod.ext ha.symm hb.symm)
      rw [homogeneous_support (hq b) hb,mul_zero]
    · rw [homogeneous_support (hp a) (show wt (order J) l ≠ a from by rwa [weightLength]),zero_mul]

theorem unit_read (w : List J) :
    readList k J (put 0 (word k [])) w = if w=[] then 1 else 0 := by
  change put 0 (word k []) w.length w = _
  cases w <;> simp [word_value]

theorem read_single (v w : List J) :
    readList k J (put v.length (word k v)) w = if w=v then 1 else 0 := by
  change put v.length (word k v) w.length w = _
  rw [put_at]
  by_cases h : w=v
  · subst w;simp [word_value]
  · rw [if_neg h];split <;> simp [word_value,h]

#print axioms convolution_value
#print axioms read_single
end HigherReconstruction.PCDual.GZ.Jacobi
