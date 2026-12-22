import HigherReconstruction.HR67VdBChosenLengthOneFrame

/-! The ℓz block of the chosen frame as a linear map into the original
complete coefficient product, before any outer comparison or d. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient Literal
open scoped Classical

universe u
variable {k I J : Type u} [Field k]

def vdBOriginalTimeArray : (I → k) →ₗ[k] (Letter I J → k) where
  toFun s := fun
    | .inl _ => 0
    | .inr i => s i
  map_add' x y := by
    funext l
    rcases l with a | i
    · change 0 = (0 : k) + 0
      rw [zero_add]
    · rfl
  map_smul' c x := by
    funext l
    rcases l with a | i
    · change 0 = c • (0 : k)
      rw [smul_zero]
    · rfl

def vdBOriginalCompletedTimeMap (q : GradedQuiver I J) :
    (I → k) →ₗ[k] ((PCDual.GZ.gamma q).Path → k) :=
  (vdBNativeOneLetterInsert (PCDual.GZ.gamma q)).comp vdBOriginalTimeArray

theorem vdBOriginalCompletedTimeMap_letter (q : GradedQuiver I J) (s : I → k) (i : I) :
    originalNativeLengthOneProjection (PCDual.GZ.gamma q)
      (vdBOriginalCompletedTimeMap q s) (PCDual.GZ.time i) = s i := rfl

section Frame
variable {B W V : I → I → Type u}
  [∀ i j, AddCommGroup (W i j)] [∀ i j, Module k (W i j)]
  [∀ i j, AddCommGroup (V i j)] [∀ i j, Module k (V i j)]
  (basis : ∀ i j, Module.Basis (B i j) k (W i j))
  (eta : ∀ i j, V i j ≃ₗ[k] (W i j →ₗ[k] k))

theorem vdBChosenNativeTimeBlock_read (s : I → k) :
    vdBChosenNativeGeneratorMap basis eta (0, (0, s)) =
      vdBOriginalCompletedTimeMap (vdBChosenQuiver B) s := by
  let q := PCDual.GZ.gamma (vdBChosenQuiver B)
  change vdBNativeOneLetterInsert q (vdBChosenFirstLetterArray basis eta (0, (0, s))) =
    vdBNativeOneLetterInsert q (vdBOriginalTimeArray s)
  apply congrArg (fun x : Letter I (VdBChosenArrowIndex B) → k => vdBNativeOneLetterInsert q x)
  funext l
  rcases l with ((a | a) | i)
  · change (basis a.1 a.2.1).repr (0 : W a.1 a.2.1) a.2.2 = 0
    simp
  · change eta a.1 a.2.1 (0 : V a.1 a.2.1) (basis a.1 a.2.1 a.2.2) = 0
    simp
  · rfl

end Frame

#print axioms vdBOriginalCompletedTimeMap_letter
#print axioms vdBChosenNativeTimeBlock_read
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
