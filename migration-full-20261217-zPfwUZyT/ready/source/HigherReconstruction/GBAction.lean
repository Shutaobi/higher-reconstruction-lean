import HigherReconstruction.GBRows

/-!
# An explicit eleven-dimensional representation of the deleted diagram
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted
open Edge
universe u
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]
set_option maxHeartbeats 1800000



def regular (K : Type u) [Field K] : Arms (Op K) where
  E := mask
  gone := by
    apply LinearMap.ext
    intro x;funext i;fin_cases i <;> simp [mask_apply,rowSrc]
  one := by
    apply LinearMap.ext
    intro x;funext i;fin_cases i <;> simp [mask_apply,rowSrc]
  ortho := orthogonal
  U := actU
  V' := actV'
  P := actP
  Q' := actQ'
  sU := by
    apply LinearMap.ext
    intro x;funext i;fin_cases i <;> simp [Module.End.mul_apply,actU,mask_apply,rowSrc]
  tU := by
    apply LinearMap.ext
    intro x;funext i;fin_cases i <;> simp [Module.End.mul_apply,actU,mask_apply,rowSrc]
  sV := by
    apply LinearMap.ext
    intro x;funext i;fin_cases i <;> simp [Module.End.mul_apply,actV',mask_apply,rowSrc]
  tV := by
    apply LinearMap.ext
    intro x;funext i;fin_cases i <;> simp [Module.End.mul_apply,actV',mask_apply,rowSrc]
  sP := by
    apply LinearMap.ext
    intro x;funext i;fin_cases i <;> simp [Module.End.mul_apply,actP,mask_apply,rowSrc]
  tP := by
    apply LinearMap.ext
    intro x;funext i;fin_cases i <;> simp [Module.End.mul_apply,actP,mask_apply,rowSrc]
  sQ := by
    apply LinearMap.ext
    intro x;funext i;fin_cases i <;> simp [Module.End.mul_apply,actQ',mask_apply,rowSrc]
  tQ := by
    apply LinearMap.ext
    intro x;funext i;fin_cases i <;> simp [Module.End.mul_apply,actQ',mask_apply,rowSrc]
  center := by
    apply LinearMap.ext
    intro x;funext i;fin_cases i <;> simp [Module.End.mul_apply,actU,actV',actP,actQ']
  left := by
    apply LinearMap.ext
    intro x;funext i;fin_cases i <;> simp [Module.End.mul_apply,actU,actV']
  right := by
    apply LinearMap.ext
    intro x;funext i;fin_cases i <;> simp [Module.End.mul_apply,actP,actQ']

#print axioms regular
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted

