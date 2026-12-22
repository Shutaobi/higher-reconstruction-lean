import D5ActualMarkedGlobalFixedColumnEquiv
import D5ActualMarkedSpecializationFreeCorner

/-! The actual free diagonal End column evaluates on its literal
projector to the unit of the actual structure sheaf.  Consequently
its freeness is exactly bijectivity of the same scheme scalar map. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {R : Type u} [CommRing R]
variable (a : R →+* chartRing (⊤ : X.Opens)) {T : X.Modules}
variable (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
variable (split : j ≫ p = 𝟙 _)

include split in
theorem nativeActualOriginalFreeMark_idempotent :
    (End.of (p ≫ j)) * (End.of (p ≫ j)) = End.of (p ≫ j) := by
  change (p ≫ j) ≫ (p ≫ j) = p ≫ j
  rw [Category.assoc, ← Category.assoc j p j, split, Category.id_comp]

def nativeActualOriginalFreeMarkSummand : NativeActualMarkedModuleSummand T (End.of (p ≫ j)) :=
  ⟨nativeStructureModule X, j, p, split, rfl⟩

def nativeActualOriginalFreeMarkEval
    (e : End T) (read : e = End.of (p ≫ j)) :
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R (NativeActualGlobalSections (nativeStructureModule X)) :=
      nativeActualGlobalSectionBaseModule a (nativeStructureModule X)
    Time.fixed (R := R) e e ≃ₗ[R] NativeActualGlobalSections (nativeStructureModule X) := by
  subst e
  exact nativeActualMarkedGlobalFixedColumnEquiv a j p split (nativeActualOriginalFreeMarkSummand j p split)

theorem nativeActualOriginalFreeMarkEval_reads_one
    (e : End T) (read : e = End.of (p ≫ j)) (he : e * e = e) :
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R (NativeActualGlobalSections (nativeStructureModule X)) :=
      nativeActualGlobalSectionBaseModule a (nativeStructureModule X)
    nativeActualOriginalFreeMarkEval a j p split e read (Time.fixedDiagonalUnit (R := R) e he) =
      (1 : chartRing (⊤ : X.Opens)) := by
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Module R (NativeActualGlobalSections (nativeStructureModule X)) :=
    nativeActualGlobalSectionBaseModule a (nativeStructureModule X)
  subst e
  let v : NativeActualGlobalSections T := j.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens))
  change nativeActualGlobalSectionBaseMap a p
    (nativeActualGlobalEndPush a T (End.of (p ≫ j)) v) = (1 : chartRing (⊤ : X.Opens))
  rw [nativeActualGlobalEndPush_reads_original_mark a j p (End.of (p ≫ j)) rfl]
  change p.val.app (op (⊤ : X.Opens)) (j.val.app (op (⊤ : X.Opens))
    (p.val.app (op (⊤ : X.Opens)) (j.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens))))) =
      (1 : chartRing (⊤ : X.Opens))
  simp only [nativeStructureModule_actualSplit_unit T j p split]

theorem nativeActualOriginalFreeMarkEval_reads_scalar
    (e : End T) (read : e = End.of (p ≫ j)) (he : e * e = e) (r : R) :
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R (NativeActualGlobalSections (nativeStructureModule X)) :=
      nativeActualGlobalSectionBaseModule a (nativeStructureModule X)
    nativeActualOriginalFreeMarkEval a j p split e read (r • Time.fixedDiagonalUnit (R := R) e he) = a r := by
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Module R (NativeActualGlobalSections (nativeStructureModule X)) :=
    nativeActualGlobalSectionBaseModule a (nativeStructureModule X)
  rw [map_smul, nativeActualOriginalFreeMarkEval_reads_one a j p split e read he]
  change a r * 1 = a r
  exact mul_one _

include split in
theorem nativeActualOriginalFreeMark_freeness_iff
    (e : End T) (read : e = End.of (p ≫ j)) (he : e * e = e) :
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    Function.Bijective (fun r : R => r • Time.fixedDiagonalUnit (R := R) e he) ↔ Function.Bijective a := by
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Module R (NativeActualGlobalSections (nativeStructureModule X)) :=
    nativeActualGlobalSectionBaseModule a (nativeStructureModule X)
  let E := nativeActualOriginalFreeMarkEval a j p split e read
  let un := Time.fixedDiagonalUnit (R := R) e he
  have h (r : R) : E (r • un) = a r := nativeActualOriginalFreeMarkEval_reads_scalar a j p split e read he r
  constructor
  · intro hOld
    have hg : (fun x : R => a x) = (fun x : R => E (x • un)) := (funext h).symm
    change Function.Bijective (fun x : R => a x)
    rw [hg]
    exact E.bijective.comp hOld
  · intro ha
    have hg : (fun r : R => r • un) = (fun r : R => E.symm (a r)) := by
      funext r
      exact E.injective ((h r).trans (E.apply_symm_apply _).symm)
    rw [hg]
    exact E.symm.bijective.comp ha

#print axioms nativeActualOriginalFreeMark_idempotent
#print axioms nativeActualOriginalFreeMarkEval_reads_one
#print axioms nativeActualOriginalFreeMark_freeness_iff
end HigherReconstruction.D5ActualAffine
end
