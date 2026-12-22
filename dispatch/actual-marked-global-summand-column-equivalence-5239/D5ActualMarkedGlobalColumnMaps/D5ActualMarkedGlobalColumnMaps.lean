import D5ActualOriginalGlobalSectionColumn
import D5ActualRelativeSectionUnitMarkedSummand
import Mathlib.Algebra.Module.LinearMap.End

/-! Global sections of an actual labelled summand give, and are read
from, the original free column of the same endomorphism sheaf. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R : Type u} [CommRing R]
  (a : R →+* chartRing (⊤ : X.Opens))
variable {T : X.Modules} {e : End T}

def nativeActualMarkedGlobalColumnInclusion (p : T ⟶ nativeStructureModule X)
    (P : NativeActualMarkedModuleSummand T e) :
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R (NativeActualGlobalSections P.summand) :=
      nativeActualGlobalSectionBaseModule a P.summand
    NativeActualGlobalSections P.summand →ₗ[R] End T := by
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
  letI : Module R (NativeActualGlobalSections P.summand) :=
    nativeActualGlobalSectionBaseModule a P.summand
  exact (nativeActualOriginalGlobalSectionColumn a p).comp (nativeActualGlobalSectionBaseMap a P.incl)

def nativeActualMarkedGlobalColumnRead (j : nativeStructureModule X ⟶ T)
    (P : NativeActualMarkedModuleSummand T e) :
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R (NativeActualGlobalSections P.summand) :=
      nativeActualGlobalSectionBaseModule a P.summand
    End T →ₗ[R] NativeActualGlobalSections P.summand := by
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Module R (NativeActualGlobalSections P.summand) :=
    nativeActualGlobalSectionBaseModule a P.summand
  letI : Module R (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
  let v : NativeActualGlobalSections T := j.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens))
  let E : Module.End R (NativeActualGlobalSections T) →ₗ[R] NativeActualGlobalSections T :=
    LinearMap.applyₗ (R := R) v
  exact (nativeActualGlobalSectionBaseMap a P.proj).comp
    (E.comp (nativeActualGlobalEndPush a T).toLinearMap)

theorem nativeActualMarkedGlobalColumnRead_inclusion
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 _) (P : NativeActualMarkedModuleSummand T e)
    (x : NativeActualGlobalSections P.summand) :
    nativeActualMarkedGlobalColumnRead a j P (nativeActualMarkedGlobalColumnInclusion a p P x) = x := by
  let v : NativeActualGlobalSections T := j.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens))
  let y := nativeActualGlobalSectionBaseMap a P.incl x
  change nativeActualGlobalSectionBaseMap a P.proj
    (nativeActualGlobalEndPush a T (nativeActualOriginalGlobalSectionColumn a p y) v) = x
  calc
    _ = nativeActualGlobalSectionBaseMap a P.proj y :=
      congrArg (fun z : NativeActualGlobalSections T => nativeActualGlobalSectionBaseMap a P.proj z)
        (nativeActualOriginalGlobalSectionColumn_reads a p j split y)
    _ = nativeActualGlobalSectionBaseMap a (P.incl ≫ P.proj) x :=
      (nativeActualGlobalSectionBaseMap_comp_apply a P.incl P.proj x).symm
    _ = nativeActualGlobalSectionBaseMap a (𝟙 P.summand) x :=
      congrArg (fun f : P.summand ⟶ P.summand => nativeActualGlobalSectionBaseMap a f x) P.split
    _ = x := rfl

#print axioms nativeActualMarkedGlobalColumnInclusion
#print axioms nativeActualMarkedGlobalColumnRead
#print axioms nativeActualMarkedGlobalColumnRead_inclusion
end HigherReconstruction.D5ActualAffine
end
