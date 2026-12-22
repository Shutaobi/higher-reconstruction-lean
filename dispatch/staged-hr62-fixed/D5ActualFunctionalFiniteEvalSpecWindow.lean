import D5ActualFunctionalFiniteEvaluationSurjOnActualSpec

/-! The concrete local input to finite evaluation: one genuine Spec
open, a frame retract of the same T there, and the span of its dual
section module by the same global functionals. This is not a global
cohomology or epimorphism premise. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators

universe u
variable {X : Scheme.{u}} {T : X.Modules} {n : ℕ}

structure NativeActualFunctionalFiniteEvalSpecWindow
    (p : Fin n → (T ⟶ nativeStructureModule X)) where
  A : CommRingCat.{u}
  incl : Spec A ⟶ X
  isOpen : IsOpenImmersion incl
  rank : ℕ
  frame : letI : IsOpenImmersion incl := isOpen
    NativeActualChartFreeRetract T incl.opensRange (Fin rank)
  spans : letI : IsOpenImmersion incl := isOpen
    ∀ l : chartSections incl.opensRange T →ₗ[chartRing incl.opensRange] chartRing incl.opensRange,
      ∃ a : Fin n → chartRing incl.opensRange, ∀ x : chartSections incl.opensRange T,
        l x = ∑ i, a i * nativeActualFunctionalAt incl.opensRange (p i) x

namespace NativeActualFunctionalFiniteEvalSpecWindow
variable {p : Fin n → (T ⟶ nativeStructureModule X)}

def opens (D : NativeActualFunctionalFiniteEvalSpecWindow p) : X.Opens :=
  letI : IsOpenImmersion D.incl := D.isOpen
  D.incl.opensRange

theorem sectionSurj (D : NativeActualFunctionalFiniteEvalSpecWindow p) :
    Function.Surjective
      (fun x : chartSections D.opens (nativeActualFunctionalFiniteSource T n) =>
        (nativeActualFunctionalFiniteEvaluation p).val.app (op D.opens) x) := by
  letI : IsOpenImmersion D.incl := D.isOpen
  exact nativeActualFunctionalFiniteEvaluation_sectionSurj_onSpec (j := D.incl) p D.frame D.spans

#print axioms NativeActualFunctionalFiniteEvalSpecWindow.opens
#print axioms NativeActualFunctionalFiniteEvalSpecWindow.sectionSurj
end NativeActualFunctionalFiniteEvalSpecWindow
end HigherReconstruction.D5ActualAffine
end
