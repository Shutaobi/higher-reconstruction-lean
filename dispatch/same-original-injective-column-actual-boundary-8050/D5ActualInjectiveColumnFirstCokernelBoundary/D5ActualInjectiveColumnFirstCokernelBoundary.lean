import D5ActualInjectiveColumnFirstCokernelKernel
import D5ActualModuleSectionsVerticalCohOne

/-! The section boundary and negative section class in the very same
first injective column. These definitions do not require a split. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u
variable {X : Scheme.{u}} {E : X.Modules}

namespace NativeActualModuleInjectiveCokernelColumn
variable (P : NativeActualModuleInjectiveCokernelColumn E) (V : X.Opensᵒᵖ)

theorem firstCokernelSectionsIntoKernel_boundary
    (x : P.1.J.val.obj V) :
    P.firstCokernelSectionsIntoKernel V ((cokernel.π P.1.f).val.app V x) =
      nativeActualModuleSectionsVerticalBoundary V P.d₀ P.d₁ P.d₀_comp_d₁_zero x :=
  Subtype.ext rfl

theorem firstCokernelSectionsIntoKernel_negative_read
    (z : (cokernel P.1.f).val.obj V) :
    (P.firstCokernelSectionsIntoKernel V (-z)).val = -(P.2.1.f.val.app V z) := by
  change P.2.1.f.val.app V (-z) = -(P.2.1.f.val.app V z)
  exact map_neg (P.2.1.f.val.app V).hom z

def firstCokernelVerticalNegativeClass (z : (cokernel P.1.f).val.obj V) :
    NativeActualModuleSectionsVerticalCohOne V P.d₀ P.d₁ P.d₀_comp_d₁_zero :=
  nativeActualModuleSectionsVerticalClass V P.d₀ P.d₁ P.d₀_comp_d₁_zero
    (P.firstCokernelSectionsIntoKernel V (-z))

theorem firstCokernelVerticalNegativeClass_eq_iff
    (z z' : (cokernel P.1.f).val.obj V) :
    P.firstCokernelVerticalNegativeClass V z = P.firstCokernelVerticalNegativeClass V z' ↔
      ∃ x : P.1.J.val.obj V, (cokernel.π P.1.f).val.app V x = z' - z := by
  let L := P.firstCokernelSectionsIntoKernel V
  let B := nativeActualModuleSectionsVerticalBoundary V P.d₀ P.d₁ P.d₀_comp_d₁_zero
  have hs : (-z : (cokernel P.1.f).val.obj V) - (-z') = z' - z := by
    simp only [sub_eq_add_neg, neg_neg]
    exact add_comm _ _
  have he : L (-z) - L (-z') = L (z' - z) :=
    (map_sub L (-z) (-z')).symm.trans (congrArg (fun y => L y) hs)
  constructor
  · intro h
    have hm : L (-z) - L (-z') ∈ LinearMap.range B :=
      (Submodule.Quotient.eq (LinearMap.range B)).1 h
    obtain ⟨x, hx⟩ := hm
    exact ⟨x, (P.firstCokernelSectionsIntoKernel_bijective V).1
      ((P.firstCokernelSectionsIntoKernel_boundary V x).trans (hx.trans he))⟩
  · rintro ⟨x, hx⟩
    exact nativeActualModuleSectionsVerticalClass_eq_of_boundary V P.d₀ P.d₁
      P.d₀_comp_d₁_zero (L (-z)) (L (-z')) x
      (he.trans ((congrArg (fun y => L y) hx).symm.trans (P.firstCokernelSectionsIntoKernel_boundary V x)))

theorem firstCokernelSections_surjective_of_verticalCohSubsingleton
    (h : Subsingleton (NativeActualModuleSectionsVerticalCohOne V P.d₀ P.d₁ P.d₀_comp_d₁_zero)) :
    Function.Surjective (fun x : P.1.J.val.obj V => (cokernel.π P.1.f).val.app V x) := by
  letI : Subsingleton (NativeActualModuleSectionsVerticalCohOne V P.d₀ P.d₁ P.d₀_comp_d₁_zero) := h
  intro z
  obtain ⟨x,hx⟩ := (P.firstCokernelVerticalNegativeClass_eq_iff V 0 z).1 (Subsingleton.elim _ _)
  exact ⟨x, hx.trans (sub_zero z)⟩

#print axioms firstCokernelSectionsIntoKernel_boundary
#print axioms firstCokernelSectionsIntoKernel_negative_read
#print axioms firstCokernelVerticalNegativeClass_eq_iff
#print axioms firstCokernelSections_surjective_of_verticalCohSubsingleton
end NativeActualModuleInjectiveCokernelColumn
end HigherReconstruction.D5ActualAffine
end
