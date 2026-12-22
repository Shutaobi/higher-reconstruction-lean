import D5ActualPublishedClosedFibreSameULocalModule
import D5ActualPublishedClosedFibreWindowInsideCoordinate

/-! For the actual same-U kernel, its fixed inclusion into the
actual meet product gives jointly injective section coordinates.
The ordinary sheaf restriction to an original smaller face
restricts each of those coordinates by the literal scalar map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GenericDoubleRoot Weyl Singular HROriginalKMIndependentOldRawAtlas
open HigherReconstruction.D5ActualAffine
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)
variable (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable (s : Finset (Fin 6)) (hs : s.Nonempty)

local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Iσ" => (s.image nativeD5SixChartIndex)
local notation "Wσ" => publishedClosedFibreFiniteOpen K c i hi Iσ
local notation "Oκ" => nativeStructureModule Xκ
local notation "Lσ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt s hs

variable (j : Fin ((nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt s hs).n))

def nativeD5OriginalKappaSameUKernelInsideCoordinate
    (V : (publishedCompletedFieldFibre K c i hi (residue c)).Opens)
    (hV : V ≤ Wσ) : chartSections V Lσ →ₗ[chartRing V] chartSections V Oκ :=
  let F := nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt s hs
  let e := nativeD5OriginalKappaSameULocalProjector K U c i hi pt s hs
  (nativeD5OriginalKappaWindowInsideCoordinate K c i hi Iσ F.n V hV j).comp
    (((nativeActualModuleFixedInclusion e).val.app (op V)).hom)

theorem nativeD5OriginalKappaSameUKernelInsideCoordinate_ext
    (V : (publishedCompletedFieldFibre K c i hi (residue c)).Opens)
    (hV : V ≤ Wσ) {x y : chartSections V Lσ}
    (read : ∀ k, nativeD5OriginalKappaSameUKernelInsideCoordinate K U c i hi pt s hs k V hV x =
      nativeD5OriginalKappaSameUKernelInsideCoordinate K U c i hi pt s hs k V hV y) : x = y := by
  let X := Xκ
  let L : X.Modules := Lσ
  let F := nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt s hs
  let P : X.Modules := nativeD5OriginalKappaWindowFreeSheaf K c i hi Iσ F.n
  let e : P ⟶ P := nativeD5OriginalKappaSameULocalProjector K U c i hi pt s hs
  have he : e ≫ e = e := nativeD5OriginalKappaSameULocalProjector_idempotent K U c i hi pt s hs
  let a : L ⟶ P := nativeActualModuleFixedInclusion e
  let b : P ⟶ L := nativeActualModuleFixedProjection e he
  have ha : a.val.app (op V) x = a.val.app (op V) y :=
    nativeD5OriginalKappaWindowInsideCoordinate_ext K c i hi Iσ F.n V hV read
  have hleft (z : chartSections V L) : b.val.app (op V) (a.val.app (op V) z) = z :=
    congrArg (fun f : L ⟶ L => f.val.app (op V) z) (nativeActualModuleFixedInclusion_split e he)
  exact (hleft x).symm.trans
    ((congrArg (fun z : chartSections V P => b.val.app (op V) z) ha).trans (hleft y))

theorem nativeD5OriginalKappaSameUKernelInsideCoordinate_face
    {J : Finset (Option (Fin 5))} (h : Iσ ⊆ J) (x : chartSections Wσ Lσ) :
    let V := publishedClosedFibreFiniteOpen K c i hi J
    let hV := actualPublishedKappaFiniteWindow_le K c i hi h
    nativeD5OriginalKappaSameUKernelInsideCoordinate K U c i hi pt s hs j V hV
        (nativeActualSectionsRestriction Wσ V hV Lσ x) =
      nativeD5OriginalKappaFibreWindowRingRestrict K h c i hi
        (nativeD5OriginalKappaSameUKernelInsideCoordinate K U c i hi pt s hs j Wσ le_rfl x) := by
  let X := Xκ
  let L : X.Modules := Lσ
  let F := nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt s hs
  let P : X.Modules := nativeD5OriginalKappaWindowFreeSheaf K c i hi Iσ F.n
  let e : P ⟶ P := nativeD5OriginalKappaSameULocalProjector K U c i hi pt s hs
  let a : L ⟶ P := nativeActualModuleFixedInclusion e
  let V := publishedClosedFibreFiniteOpen K c i hi J
  let hV : V ≤ Wσ := actualPublishedKappaFiniteWindow_le K c i hi h
  let f : op Wσ ⟶ op V := (homOfLE hV).op
  let τ : L.val.presheaf ⟶ P.val.presheaf :=
    (PresheafOfModules.toPresheaf X.ringCatSheaf.val).map a.val
  let y : chartSections Wσ P := a.val.app (op Wσ) x
  have ha : a.val.app (op V) (nativeActualSectionsRestriction Wσ V hV L x) =
      nativeActualSectionsRestriction Wσ V hV P y :=
    congrArg (fun g : L.val.presheaf.obj (op Wσ) ⟶ P.val.presheaf.obj (op V) => g x)
      (τ.naturality f)
  let z := nativeD5OriginalKappaWindowInsideCoordinate K c i hi Iσ F.n V hV j
  change z (a.val.app (op V) (nativeActualSectionsRestriction Wσ V hV L x)) =
    nativeD5OriginalKappaFibreWindowRingRestrict K h c i hi
      (nativeD5OriginalKappaWindowInsideCoordinate K c i hi Iσ F.n Wσ le_rfl j y)
  exact (congrArg (fun w : chartSections V P => z w) ha).trans
    (nativeD5OriginalKappaWindowInsideCoordinate_face K c i hi Iσ F.n h y j)

#print axioms nativeD5OriginalKappaSameUKernelInsideCoordinate
#print axioms nativeD5OriginalKappaSameUKernelInsideCoordinate_ext
#print axioms nativeD5OriginalKappaSameUKernelInsideCoordinate_face
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
