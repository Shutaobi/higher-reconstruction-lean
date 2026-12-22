import HigherReconstruction.HHBCKNative
import HigherReconstruction.PeifferIWMatlis

/-! Ordinary algebra hypotheses are read on the honest localization of
dg right Λ-modules. Both the global bound and right Matlis duality are
statements there, not assumptions on normalized bar cochains. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR
open HHBarMap
universe u

variable (k Λ : Type u) [Field k] [Ring Λ] [Algebra k Λ] [Nontrivial Λ]

abbrev DerivedExt (X Y : Type u) [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X]
    [IsScalarTower k Λᵐᵒᵖ X] [AddCommGroup Y] [Module k Y]
    [Module Λᵐᵒᵖ Y] [IsScalarTower k Λᵐᵒᵖ Y] (i : ℤ) :=
  LiteralK.Ext (algebra k Λ) (rightAct k Λ X) (rightAct k Λ Y) i

def ordinaryRead (X Y : Type u) [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X]
    [IsScalarTower k Λᵐᵒᵖ X] [AddCommGroup Y] [Module k Y]
    [Module Λᵐᵒᵖ Y] [IsScalarTower k Λᵐᵒᵖ Y] (i : ℤ) :
    Ext k Λ X Y i ≃ₗ[k] DerivedExt k Λ X Y i :=
  LiteralK.nativeBarExt (algebra k Λ) (rightAct k Λ X) (rightAct k Λ Y) i

def DerivedGlobalBound : Prop :=
  ∀ (X Y : Type u) [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X]
    [IsScalarTower k Λᵐᵒᵖ X] [AddCommGroup Y] [Module k Y] [Module Λᵐᵒᵖ Y]
    [IsScalarTower k Λᵐᵒᵖ Y] (i : ℤ), 3 < i → Subsingleton (DerivedExt k Λ X Y i)

theorem global_iff : DerivedGlobalBound k Λ ↔ GlobalBound k Λ := by
  constructor
  · intro h X Y _ _ _ _ _ _ _ _ i hi
    let e := ordinaryRead k Λ X Y i
    exact ⟨fun x y => e.injective ((h X Y i hi).elim _ _)⟩
  · intro h X Y _ _ _ _ _ _ _ _ i hi
    let e := ordinaryRead k Λ X Y i
    exact ⟨fun x y => e.symm.injective ((h X Y i hi).elim _ _)⟩

variable (T : Type u) [CommRing T] [Algebra k T] [Algebra T Λ]
    (E : Type u) [AddCommGroup E] [Module k E] [Module T E] [IsScalarTower k T E]

def DerivedMatlisCY : Prop :=
  ∀ (X Y : Type u) [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X]
    [IsScalarTower k Λᵐᵒᵖ X] [AddCommGroup Y] [Module k Y] [Module Λᵐᵒᵖ Y]
    [IsScalarTower k Λᵐᵒᵖ Y] [FiniteDimensional k X] [FiniteDimensional k Y],
    letI := over T Λᵐᵒᵖ X
    letI := commute T Λᵐᵒᵖ X
    Nonempty (DerivedExt k Λ X Y 3 ≃ₗ[k] ((Y →ₗ[Λᵐᵒᵖ] X) →ₗ[T] E))

theorem matlis_iff : DerivedMatlisCY k Λ T E ↔ RightMatlisCY T k Λ E := by
  constructor
  · intro h X Y _ _ _ _ _ _ _ _ _ _
    obtain ⟨e⟩ := h X Y
    exact ⟨(ordinaryRead k Λ X Y 3).trans e⟩
  · intro h X Y _ _ _ _ _ _ _ _ _ _
    obtain ⟨e⟩ := h X Y
    exact ⟨(ordinaryRead k Λ X Y 3).symm.trans e⟩

#print axioms ordinaryRead
#print axioms global_iff
#print axioms matlis_iff
end HigherReconstruction.PeifferBar.NCCR
end
