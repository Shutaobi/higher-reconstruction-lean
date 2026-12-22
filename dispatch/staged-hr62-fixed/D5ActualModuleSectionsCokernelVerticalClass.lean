import D5ActualModuleSectionsVerticalCohOne

/-! The ordinary vertical class of minus the literal quotient section
after a given factorization d0 = (cokernel.π j) ≫ m. Independence is
with respect to an actual image of Γ(cokernel.π j), not a derived
comparison or an injective-resolution existence claim. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u
variable {X : Scheme.{u}} {E I₀ I₁ I₂ : X.Modules}

theorem nativeActualModuleSectionsCokernelFactor_cycle
    (V : X.Opensᵒᵖ) (j : E ⟶ I₀) (m : cokernel j ⟶ I₁) (d₁ : I₁ ⟶ I₂)
    (h : (cokernel.π j ≫ m) ≫ d₁ = 0) (z : (cokernel j).val.obj V) :
    d₁.val.app V (m.val.app V z) = 0 := by
  have hm : m ≫ d₁ = 0 := by
    apply (cancel_epi (cokernel.π j)).mp
    rw [← Category.assoc, h, comp_zero]
  exact congrArg (fun f : cokernel j ⟶ I₂ => f.val.app V z) hm

def nativeActualModuleSectionsCokernelVerticalNegativeCycle
    (V : X.Opensᵒᵖ) (j : E ⟶ I₀) (m : cokernel j ⟶ I₁) (d₁ : I₁ ⟶ I₂)
    (h : (cokernel.π j ≫ m) ≫ d₁ = 0) (z : (cokernel j).val.obj V) :
    LinearMap.ker (d₁.val.app V).hom :=
  ⟨m.val.app V (-z), LinearMap.mem_ker.mpr (nativeActualModuleSectionsCokernelFactor_cycle V j m d₁ h (-z))⟩

theorem nativeActualModuleSectionsCokernelVerticalNegativeCycle_sub_of_image
    (V : X.Opensᵒᵖ) (j : E ⟶ I₀) (m : cokernel j ⟶ I₁) (d₁ : I₁ ⟶ I₂)
    (h : (cokernel.π j ≫ m) ≫ d₁ = 0) (z z' : (cokernel j).val.obj V)
    (x : I₀.val.obj V) (hx : (cokernel.π j).val.app V x = z - z') :
    nativeActualModuleSectionsCokernelVerticalNegativeCycle V j m d₁ h z -
      nativeActualModuleSectionsCokernelVerticalNegativeCycle V j m d₁ h z' =
      nativeActualModuleSectionsVerticalBoundary V (cokernel.π j ≫ m) d₁ h (-x) := by
  apply Subtype.ext
  let q := cokernel.π j
  change m.val.app V (-z) - m.val.app V (-z') = m.val.app V (q.val.app V (-x))
  calc
    _ = m.val.app V (-z - (-z')) := (map_sub (m.val.app V) (-z) (-z')).symm
    _ = m.val.app V (-(z - z')) :=
      congrArg (fun y : (cokernel j).val.obj V => m.val.app V y) (by abel)
    _ = m.val.app V (-(q.val.app V x)) :=
      congrArg (fun y : (cokernel j).val.obj V => m.val.app V (-y)) hx.symm
    _ = _ := congrArg (fun y : (cokernel j).val.obj V => m.val.app V y) (map_neg (q.val.app V) x).symm

theorem nativeActualModuleSectionsCokernelVerticalNegativeClass_eq_of_image
    (V : X.Opensᵒᵖ) (j : E ⟶ I₀) (m : cokernel j ⟶ I₁) (d₁ : I₁ ⟶ I₂)
    (h : (cokernel.π j ≫ m) ≫ d₁ = 0) (z z' : (cokernel j).val.obj V)
    (x : I₀.val.obj V) (hx : (cokernel.π j).val.app V x = z - z') :
    nativeActualModuleSectionsVerticalClass V (cokernel.π j ≫ m) d₁ h
        (nativeActualModuleSectionsCokernelVerticalNegativeCycle V j m d₁ h z) =
      nativeActualModuleSectionsVerticalClass V (cokernel.π j ≫ m) d₁ h
        (nativeActualModuleSectionsCokernelVerticalNegativeCycle V j m d₁ h z') :=
  nativeActualModuleSectionsVerticalClass_eq_of_boundary V (cokernel.π j ≫ m) d₁ h _ _ (-x)
    (nativeActualModuleSectionsCokernelVerticalNegativeCycle_sub_of_image V j m d₁ h z z' x hx)

#print axioms nativeActualModuleSectionsCokernelVerticalNegativeCycle
#print axioms nativeActualModuleSectionsCokernelVerticalNegativeClass_eq_of_image
end HigherReconstruction.D5ActualAffine
end
