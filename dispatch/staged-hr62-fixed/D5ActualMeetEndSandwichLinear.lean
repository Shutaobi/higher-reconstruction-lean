import D5ActualMeetEndModuleSheaf
import D5ActualMeetEndOpenScalarCommutes

/-! Two fixed global endomorphisms act by a literal sandwich on
the original local End sheaf. This proof uses its own O-scalar,
not an abstract scalar on a different End algebra. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules}

def nativeActualMeetEndSandwichLinear (W : X.Opens) (a b : End T) :
    chartSections W (nativeActualMeetEndModuleSheaf T) →ₗ[chartRing W]
      chartSections W (nativeActualMeetEndModuleSheaf T) := by
  let A : End (nativeActualMeetCoefficientSheaf W T) := nativeActualMeetCoefficientModuleMap W a
  let B : End (nativeActualMeetCoefficientSheaf W T) := nativeActualMeetCoefficientModuleMap W b
  exact
    { toFun := fun f => A * f * B
      map_add' := by
        intro x y
        change A * (x + y) * B = A * x * B + A * y * B
        rw [mul_add, add_mul]
      map_smul' := by
        intro r x
        let s := nativeActualMeetEndOpenScalar W T r
        change A * (s * x) * B = s * (A * x * B)
        calc
          _ = (A * s) * x * B := by rw [mul_assoc A s x]
          _ = (s * A) * x * B := by
            rw [(nativeActualMeetEndOpenScalar_commutes W T r A).symm]
          _ = _ := by simp only [mul_assoc] }

theorem nativeActualMeetEndSandwichLinear_apply (W : X.Opens) (a b : End T)
    (f : chartSections W (nativeActualMeetEndModuleSheaf T)) :
    (nativeActualMeetEndSandwichLinear W a b f : End (nativeActualMeetCoefficientSheaf W T)) =
      (nativeActualMeetCoefficientModuleMap W a * f) * nativeActualMeetCoefficientModuleMap W b :=
  rfl

#print axioms nativeActualMeetEndSandwichLinear
#print axioms nativeActualMeetEndSandwichLinear_apply
end HigherReconstruction.D5ActualAffine
end
