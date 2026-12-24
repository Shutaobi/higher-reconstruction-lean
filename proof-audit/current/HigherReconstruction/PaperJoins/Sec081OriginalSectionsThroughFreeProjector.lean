import D5ActualOriginalGlobalSectionColumn
import HigherReconstruction.D5GeoCechMarkedSpecialize

/-! Only the two actual sheaves and their literal original O-column are used.
A marked endomorphism specialization acts on all original global sections by
one formula; its compatibility with the action is a theorem, not an input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
set_option autoImplicit false
set_option maxHeartbeats 850000

def originalFreeUnitVector81 {X : Scheme.{u}} {T : X.Modules}
    (j : nativeStructureModule X ⟶ T) : NativeActualGlobalSections T :=
  j.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens))

theorem originalGeometricColumnAction81 {X : Scheme.{u}} {R : Type u} [CommRing R]
    (a : R →+* chartRing (⊤ : X.Opens)) {T : X.Modules}
    (p : T ⟶ nativeStructureModule X) (h : CategoryTheory.End T) (x : NativeActualGlobalSections T) :
    nativeActualOriginalGlobalSectionColumn a p (nativeActualGlobalEndPush a T h x) =
      h * nativeActualOriginalGlobalSectionColumn a p x := by
  have nat : nativeActualUnitInclusionOfSection T (nativeActualGlobalEndPush a T h x) =
      nativeActualUnitInclusionOfSection T x ≫ h := by
    apply nativeActualUnitArrow_eq_of_globalUnit
    change (nativeActualUnitInclusionOfSection T (nativeActualGlobalEndPush a T h x)).val.app
      (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens)) =
      h.val.app (op (⊤ : X.Opens)) ((nativeActualUnitInclusionOfSection T x).val.app
        (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens)))
    rw [nativeActualUnitInclusionOfSection_reads, nativeActualGlobalSectionRestriction_id,
      nativeActualUnitInclusionOfSection_reads, nativeActualGlobalSectionRestriction_id]
    rfl
  exact (congrArg (fun m : nativeStructureModule X ⟶ T => p ≫ m) nat).trans
    (Category.assoc _ _ _).symm

theorem originalGeometricColumnFree81 {X : Scheme.{u}} {R : Type u} [CommRing R]
    (a : R →+* chartRing (⊤ : X.Opens)) {T : X.Modules}
    (p : T ⟶ nativeStructureModule X) (j : nativeStructureModule X ⟶ T) :
    nativeActualOriginalGlobalSectionColumn a p (originalFreeUnitVector81 j) = CategoryTheory.End.of (p ≫ j) := by
  have h : nativeActualUnitInclusionOfSection T (originalFreeUnitVector81 j) = j :=
    nativeActualUnitArrow_eq_of_globalUnit T _ _
      ((nativeActualUnitInclusionOfSection_reads T _ ⊤).trans (nativeActualGlobalSectionRestriction_id T _))
  exact congrArg (fun m : nativeStructureModule X ⟶ T => p ≫ m) h

theorem originalGeometricColumnEval81 {X : Scheme.{u}} {R : Type u} [CommRing R]
    (a : R →+* chartRing (⊤ : X.Opens)) {T : X.Modules}
    (p : T ⟶ nativeStructureModule X) (j : nativeStructureModule X ⟶ T)
    (h : CategoryTheory.End T) :
    nativeActualOriginalGlobalSectionColumn a p
      (nativeActualGlobalEndPush a T h (originalFreeUnitVector81 j)) = h * (CategoryTheory.End.of (p ≫ j)) :=
  (originalGeometricColumnAction81 a p h _).trans
    (congrArg (fun z : CategoryTheory.End T => h * z) (originalGeometricColumnFree81 a p j))

theorem originalGeometricColumnFixed81 {X : Scheme.{u}} {R : Type u} [CommRing R]
    (a : R →+* chartRing (⊤ : X.Opens)) {T : X.Modules}
    (p : T ⟶ nativeStructureModule X) (j : nativeStructureModule X ⟶ T) (split : j ≫ p = 𝟙 _)
    (x : NativeActualGlobalSections T) :
    nativeActualOriginalGlobalSectionColumn a p x * (CategoryTheory.End.of (p ≫ j)) = nativeActualOriginalGlobalSectionColumn a p x :=
  (originalGeometricColumnEval81 a p j _).symm.trans
    (congrArg (fun z => nativeActualOriginalGlobalSectionColumn a p z)
      (nativeActualOriginalGlobalSectionColumn_reads a p j split x))

variable {X Y : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]
  (a : R →+* chartRing (⊤ : X.Opens)) (b : S →+* chartRing (⊤ : Y.Opens))
  {T : X.Modules} {V : Y.Modules} {f : FibreMap R S}

abbrev OriginalSheafMarkedTimeCut81 (T : X.Modules) (V : Y.Modules) (f : FibreMap R S) :=
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := nativeActualGlobalEndBaseAlgebra b V
  MarkedSpecialization (Γ := CategoryTheory.End T) (Δ := CategoryTheory.End V) f

/-- Evaluate the image of the *original* extended section at the central
free unit. In particular this definition never chooses a module β_U. -/
def originalSectionsThroughFreeProjector81 (cut : OriginalSheafMarkedTimeCut81 a b T V f)
    (p : T ⟶ nativeStructureModule X) (j' : nativeStructureModule Y ⟶ V) :
    letI := nativeActualGlobalSectionBaseModule a T
    letI := nativeActualGlobalSectionBaseModule b V
    NativeActualGlobalSections T →ₛₗ[f.q] NativeActualGlobalSections V := by
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := nativeActualGlobalEndBaseAlgebra b V
  letI := nativeActualGlobalSectionBaseModule a T
  letI := nativeActualGlobalSectionBaseModule b V
  let redL : CategoryTheory.End T →ₛₗ[f.q] CategoryTheory.End V :=
    { toFun := cut.red
      map_add' := map_add cut.red
      map_smul' := fun r x => by rw [Algebra.smul_def, map_mul, cut.scalars, Algebra.smul_def] }
  let ev : CategoryTheory.End V →ₗ[S] NativeActualGlobalSections V :=
    (LinearMap.applyₗ (R := S) (originalFreeUnitVector81 j')).comp (nativeActualGlobalEndPush b V).toLinearMap
  exact (ev.comp redL).comp (nativeActualOriginalGlobalSectionColumn a p)

/-- The all-operator, all-section action square used in the t-adic lift to
q_R commutes for the *actual* map just constructed. -/
theorem originalSectionsThroughFreeProjector_action81 (cut : OriginalSheafMarkedTimeCut81 a b T V f)
    (p : T ⟶ nativeStructureModule X) (j' : nativeStructureModule Y ⟶ V)
    (z : CategoryTheory.End T) (x : NativeActualGlobalSections T) :
    letI := nativeActualGlobalEndBaseAlgebra a T
    letI := nativeActualGlobalEndBaseAlgebra b V
    originalSectionsThroughFreeProjector81 a b cut p j' (nativeActualGlobalEndPush a T z x) =
      nativeActualGlobalEndPush b V (cut.red z) (originalSectionsThroughFreeProjector81 a b cut p j' x) := by
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := nativeActualGlobalEndBaseAlgebra b V
  letI := nativeActualGlobalSectionBaseModule b V
  let u := originalFreeUnitVector81 j'
  change nativeActualGlobalEndPush b V
    (cut.red (nativeActualOriginalGlobalSectionColumn a p (nativeActualGlobalEndPush a T z x))) u = _
  rw [originalGeometricColumnAction81, map_mul, map_mul]
  rfl

#print axioms originalGeometricColumnAction81
#print axioms originalSectionsThroughFreeProjector81
#print axioms originalSectionsThroughFreeProjector_action81
end HigherReconstruction.D5ActualAffine
end
