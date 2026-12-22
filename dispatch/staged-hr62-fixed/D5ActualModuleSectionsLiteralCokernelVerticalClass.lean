import D5ActualModuleSectionsCokernelVerticalClass

/-! Use the actual first two differentials as supplied, not a replacement
vertical complex. The factor through the literal cokernel is constructed
by its ordinary universal property, and the representative lands in the
literal quotient for d0 and d1. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u
variable {X : Scheme.{u}} {E I₀ I₁ I₂ : X.Modules}

def nativeActualModuleSectionsLiteralCokernelFactor
    (j : E ⟶ I₀) (d₀ : I₀ ⟶ I₁) (w : j ≫ d₀ = 0) : cokernel j ⟶ I₁ :=
  cokernel.desc j d₀ w

theorem nativeActualModuleSectionsLiteralCokernelFactor_read
    (j : E ⟶ I₀) (d₀ : I₀ ⟶ I₁) (w : j ≫ d₀ = 0) :
    cokernel.π j ≫ nativeActualModuleSectionsLiteralCokernelFactor j d₀ w = d₀ :=
  cokernel.π_desc j d₀ w

private theorem nativeActualModuleSectionsLiteralCokernelFactor_comp_zero
    (j : E ⟶ I₀) (d₀ : I₀ ⟶ I₁) (d₁ : I₁ ⟶ I₂) (w : j ≫ d₀ = 0) (h : d₀ ≫ d₁ = 0) :
    (cokernel.π j ≫ nativeActualModuleSectionsLiteralCokernelFactor j d₀ w) ≫ d₁ = 0 :=
  (congrArg (fun f : I₀ ⟶ I₁ => f ≫ d₁)
    (nativeActualModuleSectionsLiteralCokernelFactor_read j d₀ w)).trans h

def nativeActualModuleSectionsLiteralCokernelNegativeClass
    (V : X.Opensᵒᵖ) (j : E ⟶ I₀) (d₀ : I₀ ⟶ I₁) (d₁ : I₁ ⟶ I₂)
    (w : j ≫ d₀ = 0) (h : d₀ ≫ d₁ = 0) (z : (cokernel j).val.obj V) :
    NativeActualModuleSectionsVerticalCohOne V d₀ d₁ h :=
  nativeActualModuleSectionsVerticalClass V d₀ d₁ h
    (nativeActualModuleSectionsCokernelVerticalNegativeCycle V j
      (nativeActualModuleSectionsLiteralCokernelFactor j d₀ w) d₁
      (nativeActualModuleSectionsLiteralCokernelFactor_comp_zero j d₀ d₁ w h) z)

theorem nativeActualModuleSectionsLiteralCokernelNegativeClass_eq_of_image
    (V : X.Opensᵒᵖ) (j : E ⟶ I₀) (d₀ : I₀ ⟶ I₁) (d₁ : I₁ ⟶ I₂)
    (w : j ≫ d₀ = 0) (h : d₀ ≫ d₁ = 0) (z z' : (cokernel j).val.obj V)
    (x : I₀.val.obj V) (hx : (cokernel.π j).val.app V x = z - z') :
    nativeActualModuleSectionsLiteralCokernelNegativeClass V j d₀ d₁ w h z =
      nativeActualModuleSectionsLiteralCokernelNegativeClass V j d₀ d₁ w h z' := by
  let m := nativeActualModuleSectionsLiteralCokernelFactor j d₀ w
  let h' := nativeActualModuleSectionsLiteralCokernelFactor_comp_zero j d₀ d₁ w h
  have hB : nativeActualModuleSectionsVerticalBoundary V (cokernel.π j ≫ m) d₁ h' (-x) =
      nativeActualModuleSectionsVerticalBoundary V d₀ d₁ h (-x) := by
    apply Subtype.ext
    change (cokernel.π j ≫ m).val.app V (-x) = d₀.val.app V (-x)
    exact congrArg (fun f : I₀ ⟶ I₁ => f.val.app V (-x))
      (nativeActualModuleSectionsLiteralCokernelFactor_read j d₀ w)
  exact nativeActualModuleSectionsVerticalClass_eq_of_boundary V d₀ d₁ h _ _ (-x)
    ((nativeActualModuleSectionsCokernelVerticalNegativeCycle_sub_of_image V j m d₁ h' z z' x hx).trans hB)

#print axioms nativeActualModuleSectionsLiteralCokernelFactor_read
#print axioms nativeActualModuleSectionsLiteralCokernelNegativeClass_eq_of_image
end HigherReconstruction.D5ActualAffine
end
