import HR67SameFMarkedComplementCoordinates
import D5ActualContractionFreeCoordinateMark
import HigherReconstruction.PeifferStableMap

/-! The original global End action in the marked section coordinates
of the actual complement. The nonfree module is literally the global
sections of the supplied complementary sheaf summand, not a separate M.
Neither existence of the geometric generator nor bijectivity of its
global End map is asserted here. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory

universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}
variable (f : X ⟶ Spec R) (topIso : IsIso f.appTop)
variable {T : X.Modules} (j : nativeStructureModule X ⟶ T)
  (p : T ⟶ nativeStructureModule X) (split : j ≫ p = 𝟙 _)
variable (S : NativeActualMarkedModuleSummand T (1 - End.of (p ≫ j)))

def nativeSameFMarkedGlobalEndPush :
    let a := nativeActualContractionGammaHom f
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R (NativeActualGlobalSections S.summand) :=
      nativeActualGlobalSectionBaseModule a S.summand
    End T →ₐ[R] Module.End R (R × NativeActualGlobalSections S.summand) := by
  let a := nativeActualContractionGammaHom f
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
  letI : Module R (NativeActualGlobalSections S.summand) :=
    nativeActualGlobalSectionBaseModule a S.summand
  let F := nativeActualContractionGlobalFreeSplit f topIso j p split
  let C : NativeActualGlobalSections S.summand ≃ₗ[R] LinearMap.ker F.proj :=
    nativeSameFMarkedComplementCoordinates f topIso j p split S
  let H : (R × LinearMap.ker F.proj) ≃ₗ[R] R × NativeActualGlobalSections S.summand :=
    (LinearEquiv.refl R R).prodCongr C.symm
  let A : Module.End R (R × LinearMap.ker F.proj) ≃ₐ[R]
      Module.End R (R × NativeActualGlobalSections S.summand) :=
    { H.conjRingEquiv with
      commutes' := fun r => by
        apply LinearMap.ext
        intro x
        change H (r • H.symm x) = r • x
        rw [map_smul, H.apply_symm_apply] }
  exact A.toAlgHom.comp (nativeActualContractionFreeCoordinatePush f topIso j p split)

theorem nativeSameFMarkedGlobalEndPush_free (r : R) (m : NativeActualGlobalSections S.summand) :
    let a := nativeActualContractionGammaHom f
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R (NativeActualGlobalSections S.summand) :=
      nativeActualGlobalSectionBaseModule a S.summand
    nativeSameFMarkedGlobalEndPush f topIso j p split S (End.of (p ≫ j)) (r, m) = (r, 0) := by
  let a := nativeActualContractionGammaHom f
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
  letI : Module R (NativeActualGlobalSections S.summand) :=
    nativeActualGlobalSectionBaseModule a S.summand
  let F := nativeActualContractionGlobalFreeSplit f topIso j p split
  let C : NativeActualGlobalSections S.summand ≃ₗ[R] LinearMap.ker F.proj :=
    nativeSameFMarkedComplementCoordinates f topIso j p split S
  let H : (R × LinearMap.ker F.proj) ≃ₗ[R] R × NativeActualGlobalSections S.summand :=
    (LinearEquiv.refl R R).prodCongr C.symm
  let τ := nativeActualContractionFreeCoordinatePush f topIso j p split
  have pre : H.symm (r, m) = (r, C m) := rfl
  have h : τ (End.of (p ≫ j)) (r, C m) = (r, 0) :=
    nativeActualContractionFreeCoordinatePush_reads_original_mark f topIso j p split
      (End.of (p ≫ j)) rfl (r, C m)
  change H (τ (End.of (p ≫ j)) (H.symm (r, m))) = (r, 0)
  rw [pre, h]
  change ((r, C.symm 0) : R × NativeActualGlobalSections S.summand) = (r, 0)
  rw [map_zero]

theorem nativeSameFMarkedGlobalEndPush_free_mark :
    let a := nativeActualContractionGammaHom f
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R (NativeActualGlobalSections S.summand) :=
      nativeActualGlobalSectionBaseModule a S.summand
    nativeSameFMarkedGlobalEndPush f topIso j p split S (End.of (p ≫ j)) =
      (FiniteQuotient.Standard.C R (NativeActualGlobalSections S.summand)).e := by
  let a := nativeActualContractionGammaHom f
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Module R (NativeActualGlobalSections S.summand) :=
    nativeActualGlobalSectionBaseModule a S.summand
  apply LinearMap.ext
  rintro ⟨r, m⟩
  exact nativeSameFMarkedGlobalEndPush_free f topIso j p split S r m

#print axioms nativeSameFMarkedGlobalEndPush
#print axioms nativeSameFMarkedGlobalEndPush_free
#print axioms nativeSameFMarkedGlobalEndPush_free_mark
end HigherReconstruction.D5ActualAffine
end
