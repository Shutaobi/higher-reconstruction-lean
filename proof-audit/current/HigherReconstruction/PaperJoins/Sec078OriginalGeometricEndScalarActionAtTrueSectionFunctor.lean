import HigherReconstruction.PaperJoins.Sec078CanonicalVdBPushendOnSections
import D5ActualGlobalEndPush
import D5ActualContractionGammaHomNaturality

/-! The original scalar action on End_X(T) is the scalar section of O_X
pulled from the actual affine base. Thus VdB's ordinary bijectivity
supplies a k-algebra comparison without separately postulating the
k-linearity of its evaluator or choosing an algebra structure on End_X(T).
All objects are the same f and T of the original sections functor. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.OriginalCurveMark
open AlgebraicGeometry CategoryTheory Opposite
open scoped ModuleCat.Algebra

variable {k : Type} [Field k] {R : CommRingCat.{0}} [Algebra k R]
  {X : Scheme.{0}} (f : X ⟶ Spec R) (T : X.Modules)

/-- Actual pulled scalar action on all opens of the given sheaf T.
In particular it is not the action transported from an arbitrary equivalence. -/
def originalGeometricEndCoefficientAlgebra78 : Algebra k (CategoryTheory.End T) :=
  nativeActualGlobalEndBaseAlgebra
    ((nativeActualContractionGammaHom f).comp (algebraMap k R)) T

set_option maxHeartbeats 1200000 in
theorem originalGeometricEndCoefficientOnSections78
    (c : k) (s : (sections78 f).obj T) :
    letI : Algebra k (CategoryTheory.End T) := originalGeometricEndCoefficientAlgebra78 f T
    ((sections78 f).map ((algebraMap k (CategoryTheory.End T) c).asHom)).hom s =
      (algebraMap k (Module.End R ((sections78 f).obj T)) c) s := by
  let a := nativeActualContractionGammaHom f
  letI : Algebra k (CategoryTheory.End T) := originalGeometricEndCoefficientAlgebra78 f T
  change evalLinear (⊤ : X.Opens) T
      (nativeActualGlobalEnd_scalar T (a (algebraMap k R c))) s =
    (algebraMap k (Module.End R ((sections78 f).obj T)) c) s
  rw [nativeActualGlobalEnd_scalar_reads, nativeActualGlobalRingRestriction_id]
  rfl

/-- Only the exact named VdB 3.2.10 ordinary evaluation bijectivity remains.
The map used on every actual endomorphism is the genuine functorial map
already used in the original marked ideal and ordinary contraction quotient. -/
def originalVdBSectionsEquivFromGeometricScalars78
    (bij : Function.Bijective (fun z : CategoryTheory.End T =>
      ((sections78 f).map z.asHom).hom)) :
    letI : Algebra k (CategoryTheory.End T) := originalGeometricEndCoefficientAlgebra78 f T
    CategoryTheory.End T ≃ₐ[k] Module.End R ((sections78 f).obj T) := by
  letI : Algebra k (CategoryTheory.End T) := originalGeometricEndCoefficientAlgebra78 f T
  exact originalVdBSectionsEquiv78 f T bij (originalGeometricEndCoefficientOnSections78 f T)

theorem originalVdBSectionsEquivFromGeometricScalars_apply78
    (bij : Function.Bijective (fun z : CategoryTheory.End T =>
      ((sections78 f).map z.asHom).hom))
    (z : CategoryTheory.End T) :
    letI : Algebra k (CategoryTheory.End T) := originalGeometricEndCoefficientAlgebra78 f T
    originalVdBSectionsEquivFromGeometricScalars78 (k:=k) f T bij z =
      ((sections78 f).map z.asHom).hom := rfl

#print axioms originalGeometricEndCoefficientAlgebra78
#print axioms originalGeometricEndCoefficientOnSections78
#print axioms originalVdBSectionsEquivFromGeometricScalars78
#print axioms originalVdBSectionsEquivFromGeometricScalars_apply78
end HigherReconstruction.D5ActualAffine.OriginalCurveMark
end
