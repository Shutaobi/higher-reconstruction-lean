import HigherReconstruction.GJQuot
import HigherReconstruction.GJTimes

/-!
# The complete noncommutative power-series ring and its actual Jacobi algebra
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

def valid (k J : Type u) [Field k] : Submodule k (Series k J) where
  carrier := {P | Valid P}
  zero_mem' := fun d => (homogeneous k (order J) d).zero_mem
  add_mem' := fun hp hq d => (homogeneous k (order J) d).add_mem (hp d) (hq d)
  smul_mem' := fun c _ hp d => (homogeneous k (order J) d).smul_mem c (hp d)

abbrev Formal (k J : Type u) [Field k] := ↥(valid k J)

def empty (k J : Type u) [Field k] : Formal k J := ⟨put 0 (word k []),put_graded (word_mem _ _ rfl)⟩

def compose (k J : Type u) [Field k] : Formal k J →ₗ[k] Formal k J →ₗ[k] Formal k J :=
  LinearMap.mk₂ k (fun P Q => ⟨times P.val Q.val,Graded.times P.property Q.property⟩)
    (by intro x y z;apply Subtype.ext;funext n;
        simp [times,Finset.sum_add_distrib])
    (by intro c x y;apply Subtype.ext;funext n;
        simp [times,Finset.smul_sum])
    (by intro x y z;apply Subtype.ext;funext n;
        simp [times,Finset.sum_add_distrib])
    (by intro c x y;apply Subtype.ext;funext n;
        simp [times,Finset.smul_sum])

theorem compose_value (P Q : Formal k J) :
    (compose k J P Q).val = times P.val Q.val := rfl

theorem empty_left (P : Formal k J) : compose k J (empty k J) P = P := by
  apply Subtype.ext
  apply eq_of_read (compose k J _ _).property P.property
  funext w
  rw [compose_value,convolution_value (empty k J).property P.property,sumCuts_only_first]
  · change readList k J (put 0 (word k [])) [] * _ = _
    rw [unit_read,if_pos rfl,one_mul]
  · intro l t hl
    change readList k J (put 0 (word k [])) l * _ = 0
    rw [unit_read,if_neg hl,zero_mul]

theorem empty_right (P : Formal k J) : compose k J P (empty k J) = P := by
  apply Subtype.ext
  apply eq_of_read (compose k J _ _).property P.property
  funext w
  rw [compose_value,convolution_value P.property (empty k J).property,
    HigherReconstruction.CompletedPathProduct.sumCuts_only_last]
  · change _ * readList k J (put 0 (word k [])) [] = _
    rw [unit_read,if_pos rfl,mul_one]
  · intro l t ht
    change _ * readList k J (put 0 (word k [])) t = 0
    rw [unit_read,if_neg ht,mul_zero]

def formal (k J : Type u) [Field k] : Bilin k (Formal k J) where
  one := empty k J
  mul := compose k J
  left := empty_left
  right := empty_right
  assoc := fun P Q R => Subtype.ext (times_assoc P.val Q.val R.val)

def relations (W : Series k J) : Submodule k (Formal k J) :=
  (jac (order J) W).comap (valid k J).subtype

theorem relations_two (W : Series k J) : (formal k J).Two (relations W) where
  left P Q h := (jac_closed (order J) W).left P.val Q.val P.property h
  right P Q h := (jac_closed (order J) W).right P.val Q.val h Q.property

def jacobi (W : Series k J) : Bilin k (Formal k J ⧸ relations W) :=
  (relations_two W).quotient

#print axioms compose_value
#print axioms formal
#print axioms relations_two
#print axioms jacobi
end HigherReconstruction.PCDual.GZ.Jacobi
