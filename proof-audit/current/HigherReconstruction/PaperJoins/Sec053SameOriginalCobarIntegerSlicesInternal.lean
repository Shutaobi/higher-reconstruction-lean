import HigherReconstruction.PaperJoins.Sec025OriginalCobarDGCategory
import HigherReconstruction.PaperJoins.Sec053SameModelOneObjectPositiveRows
import HigherReconstruction.HHBarGrading

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC

open BarTriangular HHBarMap
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw.Composable.ColoredQuotient21
open scoped BigOperators

variable {k J O : Type} [Field k] {H : Incidence J O} {g : J → ℤ} {u : O → J} {m : Ops k J}

private theorem rawProjectionOnSlice (i t : O) (n j : ℤ) (v : Macro H i t →₀ k)
    (hv : v ∈ originalSourceIntSlice21 (H:=H) k g i t j) :
    macroIntProject21 k g i t n v = if j=n then v else 0 := by
  classical
  have expand : (∑ P ∈ v.support, Finsupp.single P (v P)) = v := Finsupp.sum_single v
  calc
    macroIntProject21 k g i t n v =
        macroIntProject21 k g i t n (∑ P ∈ v.support, Finsupp.single P (v P)) :=
      congrArg (macroIntProject21 (H:=H) k g i t n) expand.symm
    _ = ∑ P ∈ v.support, macroIntProject21 k g i t n (Finsupp.single P (v P)) := by
      rw [map_sum]
    _ = ∑ P ∈ v.support, (if j=n then Finsupp.single P (v P) else 0) := by
      apply Finset.sum_congr rfl
      intro P hP
      have hd : macroIntDegree21 g P = j := (Finsupp.mem_supported k _).mp hv hP
      rw [macroIntProject21, Finsupp.linearCombination_single, hd]
      by_cases h : j=n
      · simp only [if_pos h, Finsupp.smul_single', mul_one]
      · simp only [if_neg h, smul_zero]
    _ = if j=n then v else 0 := by
      by_cases h : j=n
      · simpa only [if_pos h] using expand
      · simp only [if_neg h, Finset.sum_const_zero]

/-- The original, homogeneous unit quotient is the internal direct sum
of precisely its actual integer slices; there is no completion and no
assumed degreewise inclusion. -/
theorem originalQuotientSlices_internal53 (V : Objectwise H g u m) (i t : O) :
    DirectSum.IsInternal (originalCobarSlice21 V i t) := by
  classical
  let K := unitSpan V i t
  let proj (n : ℤ) : ((Macro H i t →₀ k) ⧸ K) →ₗ[k] ((Macro H i t →₀ k) ⧸ K) :=
    (actual_integer_projection_on_original_quotient21 V i t n).exists.choose
  have evaluate (n : ℤ) (a : Macro H i t →₀ k) :
      proj n (K.mkQ a) = K.mkQ (macroIntProject21 k g i t n a) :=
    (actual_integer_projection_on_original_quotient21 V i t n).exists.choose_spec a
  apply HHBarMap.internal_of_weight_projection (originalCobarSlice21 V i t) proj
  · apply top_unique
    intro z htop
    clear htop
    obtain ⟨a,rfl⟩ := K.mkQ_surjective z
    let S := ⨆ n : ℤ, originalCobarSlice21 V i t n
    change K.mkQ a ∈ S
    induction a using Finsupp.induction_linear with
    | zero => simpa only [map_zero] using S.zero_mem
    | add a b ha hb =>
      rw [map_add]
      exact S.add_mem ha hb
    | single P c =>
      apply (le_iSup (originalCobarSlice21 V i t) (macroIntDegree21 g P))
      exact ⟨Finsupp.single P c, Finsupp.single_mem_supported k _ rfl, rfl⟩
  · intro n z hz
    obtain ⟨a,ha,rfl⟩ := hz
    change proj n (K.mkQ a) = K.mkQ a
    rw [evaluate, rawProjectionOnSlice i t n n a ha, if_pos rfl]
  · intro n j different z hz
    obtain ⟨a,ha,rfl⟩ := hz
    change proj n (K.mkQ a) = 0
    rw [evaluate, rawProjectionOnSlice i t n j a ha, if_neg different, map_zero]

/-- The exact cohomologically minimal M chosen in §5, with its own unit. -/
theorem sameModelQuotientSlices_internal53 {R : Type} [Ring R] [Algebra k R] (M : Model k J R)
    (hm : ∀ a, M.m [a] = 0) :
    DirectSum.IsInternal (originalCobarSlice21 (OneNativeObject.objectwise M hm) PUnit.unit PUnit.unit) :=
  originalQuotientSlices_internal53 (OneNativeObject.objectwise M hm) PUnit.unit PUnit.unit

#print axioms originalQuotientSlices_internal53
#print axioms sameModelQuotientSlices_internal53
end HigherReconstruction.HHPrimitive.COS.OneObjectPresentationPC
end
