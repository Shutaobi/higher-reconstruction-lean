import D5ActualPublishedClosedFibreWindowFreeMeetInjective
import D5ActualPublishedClosedFibreSameULocalModule

/-! Incoming maps into the actual original same-U kernel are
determined on the opens inside its own fibre face. On any ambient
open the native split inclusion detects equality after the meet
restriction, with no outside faithfulness premise. -/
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

theorem nativeD5OriginalKappaSameULocal_restrictToMeet_injective
    (V : (publishedCompletedFieldFibre K c i hi (residue c)).Opens) :
    Function.Injective (fun x : chartSections V Lσ =>
      nativeActualSectionsRestriction V (V ⊓ Wσ) inf_le_left Lσ x) := by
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
  let τ : L.val.presheaf ⟶ P.val.presheaf :=
    (PresheafOfModules.toPresheaf X.ringCatSheaf.val).map a.val
  have read (z : chartSections V L) :
      a.val.app (op Z) (rL z) = rP (a.val.app (op V) z) :=
    congrArg (fun p : L.val.presheaf.obj (op V) ⟶ P.val.presheaf.obj (op Z) => p z)
      (τ.naturality f)
  have split (z : chartSections V L) : b.val.app (op V) (a.val.app (op V) z) = z :=
    congrArg (fun p : L ⟶ L => p.val.app (op V) z) (nativeActualModuleFixedInclusion_split e he)
  intro x y hxy
  have hp : rP (a.val.app (op V) x) = rP (a.val.app (op V) y) :=
    (read x).symm.trans
      ((congrArg (fun z : chartSections Z L => a.val.app (op Z) z) hxy).trans (read y))
  have ha : a.val.app (op V) x = a.val.app (op V) y :=
    nativeD5OriginalKappaWindowFree_restrictToMeet_injective K c i hi Iσ F.n V hp
  exact (split x).symm.trans
    ((congrArg (fun z : chartSections V P => b.val.app (op V) z) ha).trans (split y))

theorem nativeD5OriginalKappaSameULocal_hom_ext_inside
    {M : (publishedCompletedFieldFibre K c i hi (residue c)).Modules} {f g : M ⟶ Lσ}
    (read : ∀ (V : (publishedCompletedFieldFibre K c i hi (residue c)).Opens), V ≤ Wσ →
      ∀ x : chartSections V M, f.val.app (op V) x = g.val.app (op V) x) : f = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro y
  let Z := V.unop ⊓ Wσ
  let h : Z ≤ V.unop := inf_le_left
  let z := nativeActualSectionsRestriction V.unop Z h M y
  let η : V ⟶ op Z := (homOfLE h).op
  let ρ := nativeActualSectionsRestriction V.unop Z h Lσ
  apply nativeD5OriginalKappaSameULocal_restrictToMeet_injective K U c i hi pt s hs V.unop
  change ρ (f.val.app V y) = ρ (g.val.app V y)
  calc
    _ = f.val.app (op Z) z := (PresheafOfModules.naturality_apply f.val η y).symm
    _ = g.val.app (op Z) z := read Z inf_le_right z
    _ = _ := PresheafOfModules.naturality_apply g.val η y

#print axioms nativeD5OriginalKappaSameULocal_restrictToMeet_injective
#print axioms nativeD5OriginalKappaSameULocal_hom_ext_inside
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
