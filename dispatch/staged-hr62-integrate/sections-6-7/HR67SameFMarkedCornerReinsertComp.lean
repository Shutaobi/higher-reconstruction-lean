import HR67SameFMarkedCornerMaps

/-! Composition of two actual arrows sharing a marked middle sheaf.
Multiplication in End uses the reverse of the displayed composition
order; no two unrelated middle splittings are compared. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualMarkedModuleSummand

open AlgebraicGeometry CategoryTheory

universe u
variable {X : Scheme.{u}} {T : X.Modules} {a b c : End T}
  (A : NativeActualMarkedModuleSummand T a) (B : NativeActualMarkedModuleSummand T b)
  (C : NativeActualMarkedModuleSummand T c)

theorem cornerReinsert_comp (g : A.summand ⟶ B.summand) (h : B.summand ⟶ C.summand) :
    A.cornerReinsert C (g ≫ h) = B.cornerReinsert C h * A.cornerReinsert B g := by
  change A.proj ≫ (g ≫ h) ≫ C.incl =
    (A.proj ≫ g ≫ B.incl) ≫ (B.proj ≫ h ≫ C.incl)
  calc
    _ = A.proj ≫ g ≫ (𝟙 B.summand) ≫ h ≫ C.incl := by
      simp only [Category.assoc, Category.id_comp]
    _ = _ := by simp only [← B.split, Category.assoc]

#print axioms cornerReinsert_comp
end HigherReconstruction.D5ActualAffine.NativeActualMarkedModuleSummand
end
