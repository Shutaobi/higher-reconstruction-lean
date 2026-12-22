import HigherReconstruction.PeifferBoothNativeRightStalk31
import HigherReconstruction.PeifferBoothNativeRightChainCut31

/-! A genuine right-linear map gives a strict chain map of the same
stalks, with its literal value on the original module. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Corner
universe u

variable {Λ : Type u} [Ring Λ]
  {X Y : Type u} [AddCommGroup X] [Module Λᵐᵒᵖ X] [AddCommGroup Y] [Module Λᵐᵒᵖ Y]
  (f : X →ₗ[Λᵐᵒᵖ] Y)

def nativeRightStalkLinear31 (n : ℤ) :
    (nativeRightStalk31 (Λ := Λ) X).X n →ₗ[Λᵐᵒᵖ]
      (nativeRightStalk31 (Λ := Λ) Y).X n :=
  (f.comp (nativeRightStalkSub31 (Λ := Λ) X n).subtype).codRestrict
    (nativeRightStalkSub31 (Λ := Λ) Y n) (by
      intro x
      change f x.val ∈ nativeRightStalkSub31 (Λ := Λ) Y n
      by_cases hn : n = 0
      · simp [nativeRightStalkSub31, hn]
      · have h := nativeRightStalk_val_zero_of_ne31 (Λ := Λ) X n hn x
        rw [h, map_zero]
        exact (nativeRightStalkSub31 (Λ := Λ) Y n).zero_mem)

def nativeRightStalkChain31 :
    NativeRightChain31 (nativeRightStalk31 (Λ := Λ) X) (nativeRightStalk31 (Λ := Λ) Y) where
  app n := nativeRightStalkLinear31 f n
  comm n _ := by
    change 0 = nativeRightStalkLinear31 f (n + 1) 0
    exact (map_zero _).symm

theorem nativeRightStalkChain_app_val31 (n : ℤ)
    (x : (nativeRightStalk31 (Λ := Λ) X).X n) :
    ((nativeRightStalkChain31 f).app n x).val = f x.val := rfl

#print axioms nativeRightStalkChain31
#print axioms nativeRightStalkChain_app_val31
end HigherReconstruction.FiniteQuotient.Corner
