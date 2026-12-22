import HigherReconstruction.PeifferOrdBound
import HigherReconstruction.PeifferIWMatlis

/-!
# The finite-length and bounded-resolution argument for right Matlis duality
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.IW
open HHPrimitive HHPrimitive.COS HHBarMap HHArityCone
open FiniteQuotient Matlis IsLocalRing
universe u
set_option maxRecDepth 4200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 35000
variable {k R Λ E : Type u} [Field k] [CommRing R] [Ring Λ] [Nontrivial Λ]
    [Algebra k R] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ] [IsLocalRing R]
    [AddCommGroup E] [Module k E] [Module R E] [IsScalarTower k R E]


/-- Exact Ext³ instance of the IW duality equation, in the derived Hom
model given by a bounded K-projective resolution of a finite-length module.
This definition says nothing about the normalized bar presentation. -/
def OnLengths (R k Λ E : Type u) [CommRing R] [Field k] [Ring Λ] [Nontrivial Λ]
    [IsLocalRing R] [Algebra k Λ] [Algebra R Λ] [AddCommGroup E] [Module R E]
    [Module k E] [Algebra k R] [IsScalarTower k R E] : Prop :=
  ∀ (X Y : Type u) [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X]
    [IsScalarTower k Λᵐᵒᵖ X] [AddCommGroup Y] [Module k Y] [Module Λᵐᵒᵖ Y]
    [IsScalarTower k Λᵐᵒᵖ Y] [Module.Finite Λᵐᵒᵖ X] [Module.Finite Λᵐᵒᵖ Y],
    letI := over R Λᵐᵒᵖ X
    letI := commute R Λᵐᵒᵖ X
    letI := over R Λᵐᵒᵖ Y
    (∃ n : ℕ, ∀ x : X, Matlis.Killed ((maximalIdeal R)^n) x) →
    (∃ n : ℕ, ∀ y : Y, Matlis.Killed ((maximalIdeal R)^n) y) →
    ∀ D : HHBarMap.Resolution (algebra k Λ) (rightAct k Λ X), Ord.Bounded D 3 →
    Nonempty (ResolvedH D (rightAct k Λ Y) 3 ≃ₗ[k] ((Y →ₗ[Λᵐᵒᵖ] X) →ₗ[R] E))

theorem on_bar (third : ThirdProjective Λᵐᵒᵖ) (du : OnLengths R k Λ E) :
    RightMatlisCY R k Λ E := by
  intro X Y _ _ _ _ _ _ _ _ _ _
  letI := over R Λᵐᵒᵖ X
  letI := commute R Λᵐᵒᵖ X
  letI := over_tower (k:=k) R Λᵐᵒᵖ X
  letI := over R Λᵐᵒᵖ Y
  letI := over_tower (k:=k) R Λᵐᵒᵖ Y
  letI := Module.Finite.of_restrictScalars_finite k Λᵐᵒᵖ X
  letI := Module.Finite.of_restrictScalars_finite k Λᵐᵒᵖ Y
  have hx := ResidueDual.Series.finite_nil k (V:=X) (maximalIdeal R) (maximalIdeal_le_jacobson ⊥)
  have hy := ResidueDual.Series.finite_nil k (V:=Y) (maximalIdeal R) (maximalIdeal_le_jacobson ⊥)
  obtain ⟨D,d⟩ := Ord.realize (Ord.shape k Λ) 3 (third X)
  obtain ⟨e⟩ := du X Y hx hy D d
  exact ⟨(normalToResolved D (rightAct k Λ Y) 3).trans e⟩

#print axioms OnLengths
#print axioms on_bar

end HigherReconstruction.PeifferBar.NCCR.IW

