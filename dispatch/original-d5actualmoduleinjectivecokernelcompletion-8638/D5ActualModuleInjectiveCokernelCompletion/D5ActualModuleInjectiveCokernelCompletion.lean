import D5ActualModuleInjectiveCokernelColumn

/-! Complete the literal three-term prefix by choosing presentations
starting at the cokernel of its third monomorphism. No term or arrow
in degrees zero through two is re-chosen. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable {X : Scheme.{u}}

abbrev NativeActualModuleInjectiveSyzygy (X : Scheme.{u}) :=
  Σ Z : X.Modules, InjectivePresentation Z

def nativeActualModuleInjectiveSyzygyNext [EnoughInjectives X.Modules]
    (A : NativeActualModuleInjectiveSyzygy X) : NativeActualModuleInjectiveSyzygy X :=
  ⟨cokernel A.2.f, (EnoughInjectives.presentation (cokernel A.2.f)).some⟩

namespace NativeActualModuleInjectiveCokernelColumn
variable {E : X.Modules} (P : NativeActualModuleInjectiveCokernelColumn E)
variable [EnoughInjectives X.Modules]

def completionTail (n : ℕ) : NativeActualModuleInjectiveSyzygy X :=
  Nat.rec (nativeActualModuleInjectiveSyzygyNext ⟨cokernel P.2.1.f, P.2.2⟩)
    (fun _ A => nativeActualModuleInjectiveSyzygyNext A) n

def completionStage : ℕ → NativeActualModuleInjectiveSyzygy X
  | 0 => ⟨E, P.1⟩
  | 1 => ⟨cokernel P.1.f, P.2.1⟩
  | 2 => ⟨cokernel P.2.1.f, P.2.2⟩
  | n + 3 => P.completionTail n

def completionQuotient (n : ℕ) :
    (P.completionStage n).2.J ⟶ (P.completionStage (n + 1)).1 :=
  match n with
  | 0 => cokernel.π P.1.f
  | 1 => cokernel.π P.2.1.f
  | 2 => cokernel.π P.2.2.f
  | n + 3 => cokernel.π (P.completionTail n).2.f

def completionDifferential (n : ℕ) :
    (P.completionStage n).2.J ⟶ (P.completionStage (n + 1)).2.J :=
  P.completionQuotient n ≫ (P.completionStage (n + 1)).2.f

theorem completionDifferential_zero : P.completionDifferential 0 = P.d₀ := rfl

theorem completionDifferential_one : P.completionDifferential 1 = P.d₁ := rfl

#print axioms completionTail
#print axioms completionQuotient
#print axioms completionDifferential_zero
#print axioms completionDifferential_one
end NativeActualModuleInjectiveCokernelColumn
end HigherReconstruction.D5ActualAffine
end
