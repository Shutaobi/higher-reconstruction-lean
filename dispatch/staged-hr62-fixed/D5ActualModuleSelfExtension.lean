import D5ActualBundleTransportAlongIso

/-! Ordinary self-extensions in the actual scheme-module category.
Exactness is the stated kernel universal property and quotient
epi, without requiring a separately implemented derived category. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u

structure NativeActualModuleSelfExtension {X : Scheme.{u}} (U : X.Modules) where
  middle : X.Modules
  inclusion : U ⟶ middle
  quotient : middle ⟶ U
  mono_inclusion : Mono inclusion
  epi_quotient : Epi quotient
  comp_zero : inclusion ≫ quotient = 0
  kernel : ∀ (A : X.Modules) (f : A ⟶ middle), f ≫ quotient = 0 →
    ∃! l : A ⟶ U, l ≫ inclusion = f

def NativeActualModuleSelfExtension.Splits {X : Scheme.{u}} {U : X.Modules}
    (S : NativeActualModuleSelfExtension U) : Prop :=
  ∃ j : U ⟶ S.middle, j ≫ S.quotient = 𝟙 U

#print axioms NativeActualModuleSelfExtension.Splits
end HigherReconstruction.D5ActualAffine
end
