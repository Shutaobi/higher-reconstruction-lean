import HigherReconstruction.PeifferBoothNativeRightCochainCut31

/-! The actual single-degree complex of a right module over a possibly
noncommutative ring. Terms are genuine submodules of the original module. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Corner
universe u

variable {Λ : Type u} [Ring Λ]
  (X : Type u) [AddCommGroup X] [Module Λᵐᵒᵖ X]

def nativeRightStalkSub31 (n : ℤ) : Submodule Λᵐᵒᵖ X :=
  if n = 0 then ⊤ else ⊥

def nativeRightStalk31 : NativeRightCochain31 Λ where
  X n := ↥(nativeRightStalkSub31 (Λ := Λ) X n)
  d _ := 0
  dd _ _ := rfl

theorem nativeRightStalk_val_zero_of_ne31 (n : ℤ) (h : n ≠ 0)
    (x : (nativeRightStalk31 (Λ := Λ) X).X n) : x.val = 0 := by
  have hx : x.val ∈ nativeRightStalkSub31 (Λ := Λ) X n := x.property
  simpa [nativeRightStalkSub31, h] using hx

theorem nativeRightStalk_outside31 (n : ℤ) (h : n ≠ 0) :
    Subsingleton ((nativeRightStalk31 (Λ := Λ) X).X n) :=
  ⟨fun x y => Subtype.ext
    ((nativeRightStalk_val_zero_of_ne31 (Λ := Λ) X n h x).trans
      (nativeRightStalk_val_zero_of_ne31 (Λ := Λ) X n h y).symm)⟩

def nativeRightStalkZeroEquiv31 :
    (nativeRightStalk31 (Λ := Λ) X).X 0 ≃ₗ[Λᵐᵒᵖ] X where
  toFun x := x.val
  invFun a := ⟨a, by simp [nativeRightStalkSub31]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

#print axioms nativeRightStalk31
#print axioms nativeRightStalk_outside31
#print axioms nativeRightStalkZeroEquiv31
end HigherReconstruction.FiniteQuotient.Corner
