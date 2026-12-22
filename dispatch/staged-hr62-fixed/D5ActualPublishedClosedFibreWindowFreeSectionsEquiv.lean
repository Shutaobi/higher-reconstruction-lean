import D5ActualPublishedClosedFibreWindowMatrixEnd
import D5ActualModuleEvaluationFreeSectionArrow
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! Evaluation of the actual finite product of window structure
sheaves is its coordinate section module. Each coordinate is the
literal sheaf projection on the same open. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GenericDoubleRoot Weyl Singular
open HigherReconstruction.D5ActualAffine
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (c i : K) (hi : i ^ 2 = -1)
variable (I : Finset (Option (Fin 5))) (n : ℕ)
variable (V : (publishedCompletedFieldFibre K c i hi (residue c)).Opens)

local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Wκ" => publishedClosedFibreFiniteOpen K c i hi I
local notation "Cκ" => nativeActualMeetCoefficientSheaf Wκ (nativeStructureModule Xκ)
local notation "Fκ" => nativeD5OriginalKappaWindowFreeFamily K c i hi I n
local notation "Pκ" => nativeD5OriginalKappaWindowFreeSheaf K c i hi I n

def nativeD5OriginalKappaWindowFreeSectionsCoord :
    chartSections V Pκ →ₗ[chartRing V] (Fin n → chartSections V Cκ) :=
  LinearMap.pi (fun j => ((Limits.Pi.π Fκ j).val.app (op V)).hom)

theorem nativeD5OriginalKappaWindowFreeSectionsCoord_bijective :
    Function.Bijective (nativeD5OriginalKappaWindowFreeSectionsCoord K c i hi I n V) := by
  let X := Xκ
  let E := SheafOfModules.evaluation.{u} X.ringCatSheaf (op V)
  let R := X.ringCatSheaf.val.obj (op V)
  let L := isLimitOfHasProductOfPreservesLimit E Fκ
  constructor
  · intro x y h
    let a : ModuleCat.of R R ⟶ E.obj Pκ :=
      nativeActualModuleEvaluationFreeSectionArrow Pκ (op V) x
    let b : ModuleCat.of R R ⟶ E.obj Pκ :=
      nativeActualModuleEvaluationFreeSectionArrow Pκ (op V) y
    have hab : a = b := by
      apply L.hom_ext
      intro j
      apply ConcreteCategory.hom_ext
      intro r
      have hj : (Limits.Pi.π Fκ j.as).val.app (op V) x =
          (Limits.Pi.π Fκ j.as).val.app (op V) y := congrFun h j.as
      change (Limits.Pi.π Fκ j.as).val.app (op V) (r • x) =
        (Limits.Pi.π Fκ j.as).val.app (op V) (r • y)
      rw [map_smul, map_smul, hj]
    have hxy : (1 : R) • x = (1 : R) • y :=
      congrArg (fun f : ModuleCat.of R R ⟶ E.obj Pκ => f (1 : R)) hab
    exact (one_smul R x).symm.trans (hxy.trans (one_smul R y))
  · intro x
    let a (j : Fin n) : ModuleCat.of R R ⟶ E.obj (Fκ j) :=
      nativeActualModuleEvaluationFreeSectionArrow Cκ (op V) (x j)
    let A := Fan.mk (ModuleCat.of R R) a
    let f : ModuleCat.of R R ⟶ E.obj Pκ := L.lift A
    refine ⟨f (1 : R), funext fun j => ?_⟩
    have hj : f ≫ E.map (Limits.Pi.π Fκ j) = a j := L.fac A ⟨j⟩
    exact (congrArg (fun p : ModuleCat.of R R ⟶ E.obj (Fκ j) => p (1 : R)) hj).trans
      (one_smul R (x j))

def nativeD5OriginalKappaWindowFreeSectionsEquiv :
    chartSections V Pκ ≃ₗ[chartRing V] (Fin n → chartSections V Cκ) :=
  LinearEquiv.ofBijective (nativeD5OriginalKappaWindowFreeSectionsCoord K c i hi I n V)
    (nativeD5OriginalKappaWindowFreeSectionsCoord_bijective K c i hi I n V)

theorem nativeD5OriginalKappaWindowFreeSectionsEquiv_reads
    (x : chartSections V Pκ) (j : Fin n) :
    nativeD5OriginalKappaWindowFreeSectionsEquiv K c i hi I n V x j =
      (Limits.Pi.π Fκ j).val.app (op V) x := rfl

#print axioms nativeD5OriginalKappaWindowFreeSectionsEquiv
#print axioms nativeD5OriginalKappaWindowFreeSectionsEquiv_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
