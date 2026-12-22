import HigherReconstruction.HHBarUnfoldBase

namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarMarked BarCoderivation Characteristic.Unfold
universe u
variable (k : Type u) [Field k]

/-- The tensor factor on input vectors of ordinary degrees d when the
common shift is implemented by the degreewise conjugation chi(s*d). -/
theorem shift_tensor_sign (s : ℤ) (d : List ℤ) :
    (d.map fun n => koszulSign k (s*n)).prod = koszulSign k (s*d.sum) := by
  induction d with
  | nil => simp [koszulSign]
  | cons a d ih =>
    simp only [List.map_cons,List.prod_cons,ih,List.sum_cons,mul_add,koszulSign_add]

/-- An operation of ordinary degree 2-r compares its output sign to
the product of its input signs. The extra factor is chi(s*r);
especially a differential has factor chi(s) but a binary operation
has no extra factor. -/
theorem shift_operation_sign (s out : ℤ) (d : List ℤ)
    (g : out = d.sum + 2 - (d.length : ℤ)) :
    koszulSign k (s*out) = koszulSign k (s*(d.length : ℤ)) *
      (d.map fun n => koszulSign k (s*n)).prod := by
  rw [shift_tensor_sign,← koszulSign_add]
  apply sign_congr (k:=k)
  unfold Int.ModEq
  rw [g]
  have e : s * (d.sum + 2 - (d.length : ℤ)) =
      s * (d.length : ℤ) + s * d.sum + 2*(s-s*(d.length : ℤ)) := by ring
  rw [e]
  omega

/-- For an arity-r functor term (ordinary degree 1-r), the resulting
change is the complementary sign chi(s*(1-r)). -/
theorem shift_taylor_sign (s out : ℤ) (d : List ℤ)
    (g : out = d.sum + 1 - (d.length : ℤ)) :
    koszulSign k (s*out) = koszulSign k (s*(1-(d.length : ℤ))) *
      (d.map fun n => koszulSign k (s*n)).prod := by
  rw [shift_tensor_sign,← koszulSign_add,g]
  congr 1; ring

#print axioms shift_tensor_sign
#print axioms shift_operation_sign
#print axioms shift_taylor_sign
end HigherReconstruction.ContactDescent.Small.SelectedCells
