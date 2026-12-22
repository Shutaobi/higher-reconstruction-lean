import D5ActualContractionGlobalComplementRead
import D5ActualRelativeSectionUnitMarkedSummand
import D5ActualGlobalEndPush

/-! A true marked summand orthogonal to the original free mark factors
into the kernel in the existing global contraction coordinates.
Inclusion/projection and the marked end action are the original section
maps. This does not assert basicness or identify a new geometric module. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}
variable (π : X ⟶ Spec R) (topIso : IsIso π.appTop)
variable {T : X.Modules} (j : nativeStructureModule X ⟶ T)
  (p : T ⟶ nativeStructureModule X) (split : j ≫ p = 𝟙 _)
variable {e : End T} (S : NativeActualMarkedModuleSummand T e)

include split in
theorem nativeActualMarkedSummand_incl_comp_freeProj
    (orth : e ≫ (p ≫ j) = 0) : S.incl ≫ p = 0 := by
  have hp : e ≫ p = 0 := by
    calc
      e ≫ p = e ≫ (p ≫ (j ≫ p)) := by rw [split, Category.comp_id]
      _ = (e ≫ (p ≫ j)) ≫ p := by simp only [Category.assoc]
      _ = 0 := by rw [orth, CategoryTheory.Limits.zero_comp]
  calc
    S.incl ≫ p = (S.incl ≫ e) ≫ p := congrArg (· ≫ p) S.incl_mark.symm
    _ = S.incl ≫ (e ≫ p) := Category.assoc _ _ _
    _ = 0 := by rw [hp, CategoryTheory.Limits.comp_zero]

def nativeActualContractionMarkedSummandToComplement
    (orth : e ≫ (p ≫ j) = 0) :
    let a := nativeActualContractionGammaHom π
    letI : Module R (NativeActualGlobalSections T) :=
      nativeActualGlobalSectionBaseModule a T
    letI : Module R (NativeActualGlobalSections S.summand) :=
      nativeActualGlobalSectionBaseModule a S.summand
    let F := nativeActualContractionGlobalFreeSplit π topIso j p split
    NativeActualGlobalSections S.summand →ₗ[R] LinearMap.ker F.proj := by
  let a := nativeActualContractionGammaHom π
  letI : Module R (NativeActualGlobalSections T) :=
    nativeActualGlobalSectionBaseModule a T
  letI : Module R (NativeActualGlobalSections S.summand) :=
    nativeActualGlobalSectionBaseModule a S.summand
  let F := nativeActualContractionGlobalFreeSplit π topIso j p split
  let I := nativeActualGlobalSectionBaseMap a S.incl
  refine I.codRestrict (LinearMap.ker F.proj) ?_
  intro x
  apply LinearMap.mem_ker.mpr
  apply (nativeActualContractionGlobalFreeProj_eq_zero_iff π topIso j p split (I x)).2
  calc
    nativeActualGlobalSectionBaseMap a p (I x) =
        nativeActualGlobalSectionBaseMap a (S.incl ≫ p) x :=
      (nativeActualGlobalSectionBaseMap_comp_apply a S.incl p x).symm
    _ = nativeActualGlobalSectionBaseMap a (0 : S.summand ⟶ nativeStructureModule X) x :=
      congrArg (fun f : S.summand ⟶ nativeStructureModule X =>
        nativeActualGlobalSectionBaseMap a f x)
        (nativeActualMarkedSummand_incl_comp_freeProj j p split S orth)
    _ = 0 := rfl

def nativeActualContractionComplementToMarkedSummand :
    let a := nativeActualContractionGammaHom π
    letI : Module R (NativeActualGlobalSections T) :=
      nativeActualGlobalSectionBaseModule a T
    letI : Module R (NativeActualGlobalSections S.summand) :=
      nativeActualGlobalSectionBaseModule a S.summand
    let F := nativeActualContractionGlobalFreeSplit π topIso j p split
    LinearMap.ker F.proj →ₗ[R] NativeActualGlobalSections S.summand := by
  let a := nativeActualContractionGammaHom π
  letI : Module R (NativeActualGlobalSections T) :=
    nativeActualGlobalSectionBaseModule a T
  letI : Module R (NativeActualGlobalSections S.summand) :=
    nativeActualGlobalSectionBaseModule a S.summand
  let F := nativeActualContractionGlobalFreeSplit π topIso j p split
  exact (nativeActualGlobalSectionBaseMap a S.proj).comp (LinearMap.ker F.proj).subtype

theorem nativeActualContractionMarkedSummand_complement_split
    (orth : e ≫ (p ≫ j) = 0) (x : NativeActualGlobalSections S.summand) :
    nativeActualContractionComplementToMarkedSummand π topIso j p split S
      (nativeActualContractionMarkedSummandToComplement π topIso j p split S orth x) = x := by
  let a := nativeActualContractionGammaHom π
  change nativeActualGlobalSectionBaseMap a S.proj (nativeActualGlobalSectionBaseMap a S.incl x) = x
  rw [← nativeActualGlobalSectionBaseMap_comp_apply a S.incl S.proj x, S.split]
  rfl

theorem nativeActualContractionMarkedSummand_complement_mark
    (orth : e ≫ (p ≫ j) = 0) :
    let a := nativeActualContractionGammaHom π
    letI : Module R (NativeActualGlobalSections T) :=
      nativeActualGlobalSectionBaseModule a T
    let F := nativeActualContractionGlobalFreeSplit π topIso j p split
    ∀ x : LinearMap.ker F.proj,
      ((nativeActualContractionMarkedSummandToComplement π topIso j p split S orth
        (nativeActualContractionComplementToMarkedSummand π topIso j p split S x)) :
        NativeActualGlobalSections T) = nativeActualGlobalEndPush a T e x.1 := by
  let a := nativeActualContractionGammaHom π
  letI : Module R (NativeActualGlobalSections T) :=
    nativeActualGlobalSectionBaseModule a T
  let F := nativeActualContractionGlobalFreeSplit π topIso j p split
  change ∀ x : LinearMap.ker F.proj,
    ((nativeActualContractionMarkedSummandToComplement π topIso j p split S orth
      (nativeActualContractionComplementToMarkedSummand π topIso j p split S x)) :
      NativeActualGlobalSections T) = nativeActualGlobalEndPush a T e x.1
  intro x
  change nativeActualGlobalSectionBaseMap a S.incl (nativeActualGlobalSectionBaseMap a S.proj x.1) =
    nativeActualGlobalSectionBaseMap a e x.1
  rw [← nativeActualGlobalSectionBaseMap_comp_apply a S.proj S.incl x.1, S.mark]

#print axioms nativeActualMarkedSummand_incl_comp_freeProj
#print axioms nativeActualContractionMarkedSummandToComplement
#print axioms nativeActualContractionMarkedSummand_complement_split
#print axioms nativeActualContractionMarkedSummand_complement_mark
end HigherReconstruction.D5ActualAffine
end
