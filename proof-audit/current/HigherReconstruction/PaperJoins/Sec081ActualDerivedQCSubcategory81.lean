import HigherReconstruction.PaperJoins.Sec081ActualCentralPoneTestDetectionFromActualQCAffineLinks

/-! D_QC is the genuine full subcategory of the supplied ambient derived
category with quasi-coherent cohomology. The supplied ambient model,
degree-zero functor and cohomology functors must be independently
identified with actual D(O_X), H^n, [0] and translation. The construction
below does not supply their existence and cannot turn arbitrary functors
into a literature theorem. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u v w
set_option autoImplicit false

def nativeActualDerivedQCProperty81 {X : Scheme.{u}} {D : Type v} [Category.{w} D]
    (H : ℤ → D ⥤ X.Modules) : ObjectProperty D :=
  fun E => ∀ n, nativeActualAffineQC X ((H n).obj E)

structure NativeActualSchemeDerivedQCRead81 (X : Scheme.{u}) (D : Type v)
    [Category.{w} D] where
  H : ℤ → D ⥤ X.Modules
  embed : X.Modules ⥤ D
  shifts : ℤ → D ⥤ D
  degreeQC : ∀ U : NativeActualQCModules X,
    nativeActualDerivedQCProperty81 H (embed.obj U.obj)
  shiftsQC : ∀ (n : ℤ) (E : (nativeActualDerivedQCProperty81 H).FullSubcategory),
    nativeActualDerivedQCProperty81 H ((shifts n).obj E.obj)

namespace NativeActualSchemeDerivedQCRead81
variable {X : Scheme.{u}} {D : Type v} [Category.{w} D]
variable (R : NativeActualSchemeDerivedQCRead81 X D)

abbrev QC := (nativeActualDerivedQCProperty81 R.H).FullSubcategory

def degree : NativeActualQCModules X ⥤ R.QC :=
  (nativeActualDerivedQCProperty81 R.H).lift
    ((nativeActualAffineQC X).ι ⋙ R.embed) R.degreeQC

def shift (n : ℤ) : R.QC ⥤ R.QC :=
  (nativeActualDerivedQCProperty81 R.H).lift
    ((nativeActualDerivedQCProperty81 R.H).ι ⋙ R.shifts n) (R.shiftsQC n)

abbrev incl : R.QC ⥤ D := (nativeActualDerivedQCProperty81 R.H).ι

def degreeRead : R.degree ⋙ R.incl ≅ (nativeActualAffineQC X).ι ⋙ R.embed :=
  (nativeActualDerivedQCProperty81 R.H).liftCompιIso
    ((nativeActualAffineQC X).ι ⋙ R.embed) R.degreeQC

def shiftRead (n : ℤ) : R.shift n ⋙ R.incl ≅ R.incl ⋙ R.shifts n :=
  (nativeActualDerivedQCProperty81 R.H).liftCompιIso
    ((nativeActualDerivedQCProperty81 R.H).ι ⋙ R.shifts n) (R.shiftsQC n)

def qcZero [HasZeroMorphisms D] : HasZeroMorphisms R.QC where
  zero X Y := ⟨(0 : X.obj ⟶ Y.obj)⟩
  comp_zero := by
    intro X Y f Z
    change (f : X.obj ⟶ Y.obj) ≫ (0 : Y.obj ⟶ Z.obj) = (0 : X.obj ⟶ Z.obj)
    exact CategoryTheory.Limits.comp_zero
  zero_comp := by
    intro X Y Z f
    change (0 : X.obj ⟶ Y.obj) ≫ (f : Y.obj ⟶ Z.obj) = (0 : X.obj ⟶ Z.obj)
    exact CategoryTheory.Limits.zero_comp

def inclFaithful : R.incl.Faithful := inferInstance

theorem inclZeros [HasZeroMorphisms D] :
    letI := R.qcZero
    R.incl.PreservesZeroMorphisms := by
  letI := R.qcZero
  exact Functor.preservesZeroMorphisms_of_full R.incl

end NativeActualSchemeDerivedQCRead81

#print axioms NativeActualSchemeDerivedQCRead81.degreeRead
#print axioms NativeActualSchemeDerivedQCRead81.shiftRead
#print axioms NativeActualSchemeDerivedQCRead81.qcZero
#print axioms NativeActualSchemeDerivedQCRead81.inclFaithful
#print axioms NativeActualSchemeDerivedQCRead81.inclZeros
end HigherReconstruction.D5ActualAffine
end
