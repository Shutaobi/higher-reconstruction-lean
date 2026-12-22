import HR67SameFMarkedCornerMaps

/-! Preserve identity, zero, and composition when an endomorphism of
the already selected summand is reinserted into that exact corner.
This is not a unital map to the whole End: its unit is the given e. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualMarkedModuleSummand

open AlgebraicGeometry CategoryTheory

universe u
variable {X : Scheme.{u}} {T : X.Modules} {i : End T}
  (S : NativeActualMarkedModuleSummand T i)

theorem cornerReinsert_self_one : S.cornerReinsert S (1 : End S.summand) = i := by
  change S.proj ≫ (𝟙 S.summand) ≫ S.incl = i
  rw [Category.id_comp, S.mark]

theorem cornerReinsert_self_zero : S.cornerReinsert S (0 : End S.summand) = 0 := by
  change S.proj ≫ (0 : S.summand ⟶ S.summand) ≫ S.incl = 0
  simp only [Limits.zero_comp, Limits.comp_zero]

theorem cornerReinsert_self_mul (g h : End S.summand) :
    S.cornerReinsert S (g * h) = S.cornerReinsert S g * S.cornerReinsert S h := by
  change S.proj ≫ (h ≫ g) ≫ S.incl =
    (S.proj ≫ h ≫ S.incl) ≫ (S.proj ≫ g ≫ S.incl)
  calc
    _ = S.proj ≫ h ≫ (𝟙 S.summand) ≫ g ≫ S.incl := by
      simp only [Category.assoc, Category.id_comp]
    _ = _ := by simp only [← S.split, Category.assoc]

#print axioms cornerReinsert_self_one
#print axioms cornerReinsert_self_zero
#print axioms cornerReinsert_self_mul
end HigherReconstruction.D5ActualAffine.NativeActualMarkedModuleSummand
end
