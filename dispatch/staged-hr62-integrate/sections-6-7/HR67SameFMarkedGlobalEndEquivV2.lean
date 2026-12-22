import HR67SameFMarkedGlobalEndPush

/-! The exact natural evaluation in VdB 3.2.10 and the already marked
coordinates on the same f and actual complementary section module.
This consumes the bijectivity of the natural evaluation, not an
abstract order isomorphism, and does not assert that bijectivity. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory

universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}}
variable (f : X ⟶ Spec R) (topIso : IsIso f.appTop)
variable {T : X.Modules} (j : nativeStructureModule X ⟶ T)
  (p : T ⟶ nativeStructureModule X) (split : j ≫ p = 𝟙 _)
variable (S : NativeActualMarkedModuleSummand T (1 - End.of (p ≫ j)))

theorem nativeSameFMarkedGlobalEndPush_bijective_iff :
    let a := nativeActualContractionGammaHom f
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
    letI : Module R (NativeActualGlobalSections S.summand) :=
      nativeActualGlobalSectionBaseModule a S.summand
    Function.Bijective (nativeSameFMarkedGlobalEndPush f topIso j p split S) ↔
      Function.Bijective (nativeActualGlobalEndPush a T) := by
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
  let e : Module.End R (NativeActualGlobalSections T) ≃
      Module.End R (R × NativeActualGlobalSections S.summand) :=
    F.endCoordinates.toEquiv.trans H.conjRingEquiv.toEquiv
  let ev : End T → Module.End R (NativeActualGlobalSections T) := nativeActualGlobalEndPush a T
  let τ : End T → Module.End R (R × NativeActualGlobalSections S.summand) :=
    nativeSameFMarkedGlobalEndPush f topIso j p split S
  change Function.Bijective τ ↔ Function.Bijective ev
  have read (z : End T) : τ z = e (ev z) := rfl
  constructor
  · intro ht
    constructor
    · intro x y h
      apply ht.1
      exact (read x).trans ((congrArg e h).trans (read y).symm)
    · intro y
      obtain ⟨x, hx⟩ := ht.2 (e y)
      exact ⟨x, e.injective ((read x).symm.trans hx)⟩
  · intro he
    constructor
    · intro x y h
      exact he.1 (e.injective ((read x).symm.trans (h.trans (read y))))
    · intro y
      obtain ⟨x, hx⟩ := he.2 (e.symm y)
      exact ⟨x, (read x).trans ((congrArg e hx).trans (e.apply_symm_apply y))⟩

def nativeSameFMarkedGlobalEndEquiv
    (h : let a := nativeActualContractionGammaHom f
      letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
      letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
      Function.Bijective (nativeActualGlobalEndPush a T)) :
    let a := nativeActualContractionGammaHom f
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R (NativeActualGlobalSections S.summand) :=
      nativeActualGlobalSectionBaseModule a S.summand
    End T ≃ₐ[R] Module.End R (R × NativeActualGlobalSections S.summand) := by
  let a := nativeActualContractionGammaHom f
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Module R (NativeActualGlobalSections S.summand) :=
    nativeActualGlobalSectionBaseModule a S.summand
  let τ : End T →ₐ[R] Module.End R (R × NativeActualGlobalSections S.summand) :=
    nativeSameFMarkedGlobalEndPush f topIso j p split S
  exact AlgEquiv.ofBijective τ ((nativeSameFMarkedGlobalEndPush_bijective_iff f topIso j p split S).2 h)

#print axioms nativeSameFMarkedGlobalEndPush_bijective_iff
#print axioms nativeSameFMarkedGlobalEndEquiv
end HigherReconstruction.D5ActualAffine
end
