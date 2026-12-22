import HigherReconstruction.PeifferCYDelta
import HigherReconstruction.PeifferFiniteLength
import HigherReconstruction.PeifferMatlis

/-! # Passing from the Matlis form of right three-Calabi–Yau duality to the k-dual
Choose E, the injective envelope of the residue field. Only the target
of Λ-intertwiners needs the central R-action. No finiteness or duality
over the derived quotient itself is postulated.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR
open HHPrimitive COS HHBarMap
universe u

open Matlis IsLocalRing

variable {k : Type u} [Field k] (T R : Type u) [CommRing T] [Ring R]
    (X : Type u) [AddCommGroup X] [Algebra T R] [Module R X]

def over : Module T X := Module.compHom X (algebraMap T R)

theorem commute :
    letI := over T R X
    SMulCommClass R T X := by
  letI := over T R X
  refine ⟨fun r t x => ?_⟩
  symm
  change algebraMap T R t • (r • x) = r • (algebraMap T R t • x)
  rw [← mul_smul,← mul_smul,Algebra.commutes]

theorem over_tower [Algebra k T] [Algebra k R] [IsScalarTower k T R]
    [Module k X] [IsScalarTower k R X] :
    letI := over T R X
    IsScalarTower k T X := by
  letI := over T R X
  apply IsScalarTower.of_algebraMap_smul
  intro c x
  change algebraMap T R (algebraMap k T c) • x = c • x
  rw [← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_smul]

variable (k Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ] [Nontrivial Λ]
  [Algebra k T] [Algebra T Λ] [IsScalarTower k T Λ] [IsLocalRing T]
  (E : Type u) [AddCommGroup E] [Module k E] [Module T E] [IsScalarTower k T E]

def RightMatlisCY : Prop :=
  ∀ (X Y : Type u) [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X]
    [IsScalarTower k Λᵐᵒᵖ X] [AddCommGroup Y] [Module k Y] [Module Λᵐᵒᵖ Y]
    [IsScalarTower k Λᵐᵒᵖ Y] [FiniteDimensional k X] [FiniteDimensional k Y],
    letI := over T Λᵐᵒᵖ X
    letI := commute T Λᵐᵒᵖ X
    Nonempty (Ext k Λ X Y 3 ≃ₗ[k] ((Y →ₗ[Λᵐᵒᵖ] X) →ₗ[T] E))

theorem right_cy [Module.Injective T E] (s : Seed k (maximalIdeal T) E)
    (residue : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T)))
    (cy : RightMatlisCY T k Λ E) : RightCY k Λ := by
  intro X Y _ _ _ _ _ _ _ _ _ _
  letI := over T Λᵐᵒᵖ X
  letI := commute T Λᵐᵒᵖ X
  letI := over_tower (k:=k) T Λᵐᵒᵖ X
  obtain ⟨e⟩ := cy X Y
  obtain ⟨n,hn⟩ := ResidueDual.Series.finite_nil k (V:=X)
    (maximalIdeal T) (maximalIdeal_le_jacobson ⊥)
  have tor : Torsion (maximalIdeal T) (Y →ₗ[Λᵐᵒᵖ] X) := by
    intro f
    exact ⟨n,fun t ht => LinearMap.ext (fun y => hn (f y) t ht)⟩
  exact ⟨e.trans (s.comparison (Residue.of_surjective residue) tor)⟩

#print axioms right_cy
end HigherReconstruction.PeifferBar.NCCR

