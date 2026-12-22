import D5ActualPublishedClosedFibreWindowFreeMeetSurjective
import D5ActualPublishedClosedFibreSameULocalHomInsideExt

/-! Restriction to V∩Wᵢ is bijective for the same original kernel Lᵢ
on all ambient opens. The lift runs through the actual split inclusion
and projection of the very idempotent defining Lᵢ. -/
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
local notation "Lσ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt s hs

theorem nativeD5OriginalKappaSameULocal_restrictToMeet_bijective
    (V : (publishedCompletedFieldFibre K c i hi (residue c)).Opens) :
    Function.Bijective (fun x : chartSections V Lσ =>
      nativeActualSectionsRestriction V (V ⊓ Wσ) inf_le_left Lσ x) := by
  refine ⟨nativeD5OriginalKappaSameULocal_restrictToMeet_injective K U c i hi pt s hs V, ?_⟩
  let X := Xκ
  let F := nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt s hs
  let P : X.Modules := nativeD5OriginalKappaWindowFreeSheaf K c i hi Iσ F.n
  let L : X.Modules := Lσ
  let e : P ⟶ P := nativeD5OriginalKappaSameULocalProjector K U c i hi pt s hs
  have he : e ≫ e = e := nativeD5OriginalKappaSameULocalProjector_idempotent K U c i hi pt s hs
  let a : L ⟶ P := nativeActualModuleFixedInclusion e
  let b : P ⟶ L := nativeActualModuleFixedProjection e he
  let Z := V ⊓ Wσ
  let h : Z ≤ V := inf_le_left
  let f : op V ⟶ op Z := (homOfLE h).op
  let rL := nativeActualSectionsRestriction V Z h L
  let rP := nativeActualSectionsRestriction V Z h P
  intro y
  obtain ⟨x, hx⟩ := nativeD5OriginalKappaWindowFree_restrictToMeet_surjective K c i hi Iσ F.n V
    (a.val.app (op Z) y)
  refine ⟨b.val.app (op V) x, ?_⟩
  change rL (b.val.app (op V) x) = y
  calc
    _ = b.val.app (op Z) (rP x) := (PresheafOfModules.naturality_apply b.val f x).symm
    _ = b.val.app (op Z) (a.val.app (op Z) y) :=
      congrArg (fun z : chartSections Z P => b.val.app (op Z) z) hx
    _ = _ := congrArg (fun p : L ⟶ L => p.val.app (op Z) y) (nativeActualModuleFixedInclusion_split e he)

#print axioms nativeD5OriginalKappaSameULocal_restrictToMeet_bijective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
