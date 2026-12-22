import HigherReconstruction.HHBarCharBiLengthSlice

/-! The original differential on a fixed-length middle slice. This
constructs the actual top middle differential and verifies its square
from the original word coderivation, without replacing the bar or
assuming a differential on its associated graded. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k]

theorem lengthPick_strictLower_zero (n : ℕ) {x : V k A}
    (hx : x ∈ Supported k (fun w => w.length < n)) : lengthPick n x = 0 := by
  apply Finsupp.ext
  intro i
  rw [lengthPick_coeff]
  by_cases hi : (FreeMonoid.toList i).length = n
  · rw [if_pos hi]
    exact (Finsupp.mem_supported' k x).mp hx i (by
      change ¬ (FreeMonoid.toList i).length < n
      omega)
  · exact if_neg hi

theorem lengthPick_remainder_strictLower (n : ℕ) {x : V k A}
    (hx : x ∈ upperWords k A n) : x-lengthPick n x ∈ Supported k (fun w => w.length < n) := by
  refine (Finsupp.mem_supported' k _).mpr (fun i hi => ?_)
  change ¬ (FreeMonoid.toList i).length < n at hi
  rw [Finsupp.sub_apply,lengthPick_coeff]
  by_cases ht : (FreeMonoid.toList i).length = n
  · rw [if_pos ht,sub_self]
  · have hz : x i = 0 := (Finsupp.mem_supported' k x).mp hx i (by
      change ¬ (FreeMonoid.toList i).length ≤ n
      omega)
    rw [if_neg ht,sub_zero,hz]

variable {g : A → ℤ} (D : RawDG k g)

theorem barB_preserves_strictLower (n : ℕ) {x : V k A}
    (hx : x ∈ Supported k (fun w => w.length < n)) :
    D.b x ∈ Supported k (fun w => w.length < n) := by
  apply map_mem_of_single (V := Supported k (fun w : List A => w.length < n)) D.b x
  intro i hi
  have h : (FreeMonoid.toList i).length < n := (Finsupp.mem_supported k _).mp hx hi
  change D.b (word (FreeMonoid.toList i)) ∈ Supported k (fun w => w.length < n)
  exact supported_imp (upperWords_b_word D _) (fun _ he => lt_of_le_of_lt he h)

private theorem barB_exactInput_upper (n : ℕ) {x : V k A}
    (hx : x ∈ exactLengthWords k A n) : D.b x ∈ upperWords k A n := by
  apply map_mem_of_single (V := upperWords k A n) D.b x
  intro i hi
  have h : (FreeMonoid.toList i).length = n := (Finsupp.mem_supported k _).mp hx hi
  change D.b (word (FreeMonoid.toList i)) ∈ upperWords k A n
  exact h ▸ upperWords_b_word D (FreeMonoid.toList i)

def actualMiddleD (n : ℕ) : Module.End k ↥(exactLengthWords k A n) :=
  (lengthRead n).comp (D.b.comp (exactLengthWords k A n).subtype)

theorem actualMiddleD_sq (n : ℕ) (x : exactLengthWords k A n) :
    actualMiddleD D n (actualMiddleD D n x) = 0 := by
  apply Subtype.ext
  change lengthPick n (D.b (lengthPick n (D.b x.val))) = (0 : V k A)
  have h := lengthPick_strictLower_zero n
    (barB_preserves_strictLower D n (lengthPick_remainder_strictLower n
      (barB_exactInput_upper D n x.property)))
  have e : D.b (D.b x.val) = 0 := LinearMap.congr_fun D.square _
  rw [map_sub,map_sub,e,map_zero,zero_sub,neg_eq_zero] at h
  exact h

#print axioms lengthPick_remainder_strictLower
#print axioms barB_preserves_strictLower
#print axioms actualMiddleD_sq
end HigherReconstruction.Characteristic.DiagonalBar
