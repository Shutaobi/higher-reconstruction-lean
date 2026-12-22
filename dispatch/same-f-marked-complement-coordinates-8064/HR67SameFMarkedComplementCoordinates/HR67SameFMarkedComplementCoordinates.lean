import D5ActualContractionGlobalComplementMarkedSummand

/-! The actual global sections of the chosen nonfree sheaf summand
are the complement to the original free projection, when its mark
is the complementary idempotent of that same O-splitting. No
independent R-module M or global End isomorphism is required. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory

universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}
variable (f : X ⟶ Spec R) (topIso : IsIso f.appTop)
variable {T : X.Modules} (j : nativeStructureModule X ⟶ T)
  (p : T ⟶ nativeStructureModule X) (split : j ≫ p = 𝟙 _)
variable (S : NativeActualMarkedModuleSummand T (1 - End.of (p ≫ j)))

def nativeSameFMarkedComplementCoordinates :
    let a := nativeActualContractionGammaHom f
    letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
    letI : Module R (NativeActualGlobalSections S.summand) :=
      nativeActualGlobalSectionBaseModule a S.summand
    let F := nativeActualContractionGlobalFreeSplit f topIso j p split
    NativeActualGlobalSections S.summand ≃ₗ[R] LinearMap.ker F.proj := by
  let a := nativeActualContractionGammaHom f
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
  letI : Module R (NativeActualGlobalSections S.summand) :=
    nativeActualGlobalSectionBaseModule a S.summand
  let F := nativeActualContractionGlobalFreeSplit f topIso j p split
  let e₀ : End T := End.of (p ≫ j)
  have hIdem : e₀ * e₀ = e₀ := by
    change (p ≫ j) ≫ (p ≫ j) = p ≫ j
    rw [Category.assoc, ← Category.assoc j p j, split, Category.id_comp]
  have hOrth : (1 - e₀ : End T) ≫ (p ≫ j) = 0 := by
    change e₀ * (1 - e₀) = (0 : End T)
    rw [mul_sub, mul_one, hIdem, sub_self]
  let I : NativeActualGlobalSections S.summand →ₗ[R] LinearMap.ker F.proj :=
    nativeActualContractionMarkedSummandToComplement f topIso j p split S hOrth
  let D : LinearMap.ker F.proj →ₗ[R] NativeActualGlobalSections S.summand :=
    nativeActualContractionComplementToMarkedSummand f topIso j p split S
  refine { toFun := I, invFun := D, map_add' := I.map_add, map_smul' := I.map_smul
           left_inv := nativeActualContractionMarkedSummand_complement_split f topIso j p split S hOrth
           right_inv := ?_ }
  intro x
  apply Subtype.ext
  have hz : nativeActualGlobalSectionBaseMap a p x.1 = 0 :=
    (nativeActualContractionGlobalFreeProj_eq_zero_iff f topIso j p split x.1).mp
      (LinearMap.mem_ker.mp x.2)
  have he : nativeActualGlobalEndPush a T e₀ x.1 = 0 := by
    calc
      _ = nativeActualGlobalSectionBaseMap a j (nativeActualGlobalSectionBaseMap a p x.1) :=
        nativeActualGlobalEndPush_reads_original_mark a j p e₀ rfl x.1
      _ = 0 := by rw [hz, map_zero]
  change (I (D x) : NativeActualGlobalSections T) = x.1
  calc
    _ = nativeActualGlobalEndPush a T (1 - e₀) x.1 :=
      nativeActualContractionMarkedSummand_complement_mark f topIso j p split S hOrth x
    _ = x.1 := by
      rw [map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply, he, sub_zero]

#print axioms nativeSameFMarkedComplementCoordinates
end HigherReconstruction.D5ActualAffine
end
