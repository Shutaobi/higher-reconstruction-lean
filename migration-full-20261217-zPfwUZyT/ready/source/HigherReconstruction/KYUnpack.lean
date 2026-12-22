import HigherReconstruction.KYExtend

/-!
# The full word algebra and all path arrays are the same vector space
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

namespace KY
open Chain Substitution
variable {K L : Type u} [Fintype J] [Fintype K] [Fintype L]

def unpack (k J : Type u) [Field k] [Fintype J] : Big k J ≃ₗ[k] PathArray k J where
  toFun := fun x p => c k p.arrows x
  invFun := fun y => fromList (fun w => y (path w))
  left_inv := by
    intro x
    apply free_ext
    intro w
    rw [fromList_eval]
    rfl
  right_inv := by
    intro y
    funext p
    change c k p.arrows (fromList (fun w => y (path w))) = y p
    rw [fromList_eval,path_to]
  map_add' := by
    intro x y
    funext p
    exact map_add _ _ _
  map_smul' := by
    intro r x
    funext p
    exact map_smul _ _ _

theorem unpack_apply (x : Big k J) (p : Y J) : unpack k J x p = c k p.arrows x := rfl

theorem unpack_mono (k : Type u) [Field k] (w : List (Tag J)) :
    unpack k J (mono k w) = delta k w := by
  funext p
  rw [unpack_apply,mono_eval,delta_apply]
  simp only [show p = path w ↔ p.arrows = w from
    ⟨fun h => by rw [h];rfl,fun h => by rw [←h,path_to]⟩]
  by_cases h : p.arrows=w <;> simp only [h,↓reduceIte]

theorem unpack_letter (k : Type u) [Field k] (a : Tag J) :
    unpack k J (letter k a) = delta k [a] := by
  simpa only [mono_letter] using (unpack_mono k [a])

omit [Fintype J] in
theorem full_value (x : PathArray k J) (v : Vtx.{u}) (w : List (Tag J)) :
    full (graph J) x v w = x (path w) := by
  cases v
  rw [full,dif_pos (bouquet_composable _ _)]
  rfl

variable {W : Series k J} (G : Gamma (bouquet J) W)

theorem unpack_mul (x y : Big k J) :
    unpack k J (x*y) = G.ambient.mul (unpack k J x) (unpack k J y) := by
  funext p
  rw [unpack_apply,c_mul,G.product]
  change _ = HigherReconstruction.CompletedPathProduct.mul (graph J) _ _ p.start p.arrows
  rw [HigherReconstruction.CompletedPathProduct.mul]
  apply sumCuts_congr
  intro a b _
  rw [full_value,full_value]
  rfl

theorem unpack_one : unpack k J 1 = G.ambient.unit := by
  funext p
  have h := congrFun (unpack_mono (J:=J) k []) p
  change unpack k J 1 p = _ at h
  rw [G.one]
  rw [h,delta_apply]
  simp only [show p = path [] ↔ p.arrows = [] from
    ⟨fun he => by rw [he];rfl,fun he => by rw [←he,path_to]⟩]
  by_cases h : p.arrows=[] <;> simp only [h,↓reduceIte]

#print axioms unpack_mono
#print axioms unpack_mul
#print axioms unpack_one
end KY
end HigherReconstruction.PCDual.GZ.Jacobi
