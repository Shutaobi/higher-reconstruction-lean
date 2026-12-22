import D5ActualOriginalCechCoefficientSheaf

/-! An actual Čech coefficient face for the same original T.
Over V it is restriction from V ∩ W_s to V ∩ W_t. Its linearity
uses the actual two scalar restrictions from Γ(V,O); it is not
inferred from an abstract collection of section maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable {X : Scheme.{u}} {W Z : X.Opens}

def nativeActualMeetFaceArrow (h : Z ≤ W) (V : X.Opens) : V ⊓ Z ⟶ V ⊓ W :=
  homOfLE (inf_le_inf le_rfl h)

def nativeActualMeetSectionsRestriction (h : Z ≤ W) (T : X.Modules) :
    nativeActualMeetSections W T ⟶ nativeActualMeetSections Z T where
  app V := T.val.presheaf.map (nativeActualMeetFaceArrow h V.unop).op
  naturality := by
    intro U V f
    change T.val.presheaf.map ((nativeActualMeetOpenFunctor W).op.map f) ≫
        T.val.presheaf.map (nativeActualMeetFaceArrow h V.unop).op =
      T.val.presheaf.map (nativeActualMeetFaceArrow h U.unop).op ≫
        T.val.presheaf.map ((nativeActualMeetOpenFunctor Z).op.map f)
    rw [← T.val.presheaf.map_comp, ← T.val.presheaf.map_comp]
    exact congrArg (fun k : op (U.unop ⊓ W) ⟶ op (V.unop ⊓ Z) => T.val.presheaf.map k)
      (Subsingleton.elim _ _)

def nativeActualMeetCoefficientFace (h : Z ≤ W) (T : X.Modules) :
    nativeActualMeetCoefficientSheaf W T ⟶ nativeActualMeetCoefficientSheaf Z T := by
  refine ⟨PresheafOfModules.homMk (nativeActualMeetSectionsRestriction h T) ?_⟩
  intro V r x
  let a : V ⟶ op (V.unop ⊓ W) :=
    (homOfLE (inf_le_left : V.unop ⊓ W ≤ V.unop)).op
  let b : V ⟶ op (V.unop ⊓ Z) :=
    (homOfLE (inf_le_left : V.unop ⊓ Z ≤ V.unop)).op
  let f : op (V.unop ⊓ W) ⟶ op (V.unop ⊓ Z) := (nativeActualMeetFaceArrow h V.unop).op
  have square : a ≫ f = b := Subsingleton.elim _ _
  have ringSquare : X.ringCatSheaf.val.map a ≫ X.ringCatSheaf.val.map f =
      X.ringCatSheaf.val.map b := by
    rw [← X.ringCatSheaf.val.map_comp, square]
  have read : (X.ringCatSheaf.val.map f).hom ((X.ringCatSheaf.val.map a).hom r) =
      (X.ringCatSheaf.val.map b).hom r :=
    DFunLike.congr_fun (congrArg (fun k => k.hom) ringSquare) r
  let y : chartSections (V.unop ⊓ W) T := x
  change T.val.map f (((X.ringCatSheaf.val.map a)).hom r • y) =
    ((X.ringCatSheaf.val.map b)).hom r • T.val.map f y
  rw [← read]
  exact T.val.map_smul f ((X.ringCatSheaf.val.map a).hom r) y

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

def nativeD5OriginalCechCoefficientFace {s t : Finset (Fin 6)} (h : s ⊆ t) :
    nativeD5OriginalCechCoefficientSheaf K T s ⟶ nativeD5OriginalCechCoefficientSheaf K T t :=
  nativeActualMeetCoefficientFace (nativeAtlasFiniteIntersection_subset (nativeD5OriginalSixOrderedAtlas K) h) T

theorem nativeD5OriginalCechCoefficientFace_sections
    {s t : Finset (Fin 6)} (h : s ⊆ t) (V : (literalSixChartScheme K).Opens)
    (x : chartSections (nativeD5OriginalCechWindow K V s) T) :
    (nativeD5OriginalCechCoefficientFace K T h).val.app (op V) x =
      T.val.map (nativeD5OriginalCechWindow_restriction K V h).op x :=
  rfl

#print axioms nativeActualMeetSectionsRestriction
#print axioms nativeActualMeetCoefficientFace
#print axioms nativeD5OriginalCechCoefficientFace
#print axioms nativeD5OriginalCechCoefficientFace_sections
end HigherReconstruction.D5ActualAffine
end
