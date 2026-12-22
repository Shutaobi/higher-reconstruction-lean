import D5ActualPublishedClosedFibreWindowFreeTopUnitExpansion
import D5ActualPublishedClosedFibreSameUKernelInsideCoordinate

/-! The same-U kernel on an original fibre face has actual top
generators: project the free top unit sections through its specified
fixed projection. Their restrictions generate on every subopen of
that face, by the native inclusion-projection identities. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GenericDoubleRoot Weyl Singular HROriginalKMIndependentOldRawAtlas
open HigherReconstruction.D5ActualAffine
open scoped BigOperators
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)
variable (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable (s : Finset (Fin 6)) (hs : s.Nonempty)
local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Iσ" => (s.image nativeD5SixChartIndex)
local notation "Wσ" => publishedClosedFibreFiniteOpen K c i hi Iσ
local notation "Fσ" => nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt s hs
local notation "Lσ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt s hs

def nativeD5OriginalKappaSameULocalTopUnit (k : Fin ((Fσ).n)) : chartSections Wσ Lσ :=
  let e := nativeD5OriginalKappaSameULocalProjector K U c i hi pt s hs
  let he := nativeD5OriginalKappaSameULocalProjector_idempotent K U c i hi pt s hs
  (nativeActualModuleFixedProjection e he).val.app (op Wσ)
    (nativeD5OriginalKappaWindowFreeTopUnit K c i hi Iσ (Fσ).n k)

theorem nativeD5OriginalKappaSameULocalTopUnit_expansion
    (V : (publishedCompletedFieldFibre K c i hi (residue c)).Opens)
    (hV : V ≤ Wσ) (x : chartSections V Lσ) :
    (∑ k : Fin ((Fσ).n),
      (nativeD5OriginalKappaSameUKernelInsideCoordinate K U c i hi pt s hs k V hV x : chartRing V) •
        nativeActualSectionsRestriction Wσ V hV Lσ (nativeD5OriginalKappaSameULocalTopUnit K U c i hi pt s hs k)) = x := by
  let X := Xκ
  let F := Fσ
  let P : X.Modules := nativeD5OriginalKappaWindowFreeSheaf K c i hi Iσ F.n
  let L : X.Modules := Lσ
  let e : P ⟶ P := nativeD5OriginalKappaSameULocalProjector K U c i hi pt s hs
  have he : e ≫ e = e := nativeD5OriginalKappaSameULocalProjector_idempotent K U c i hi pt s hs
  let a : L ⟶ P := nativeActualModuleFixedInclusion e
  let b : P ⟶ L := nativeActualModuleFixedProjection e he
  let bV : chartSections V P →ₗ[chartRing V] chartSections V L := (b.val.app (op V)).hom
  let y : chartSections V P := a.val.app (op V) x
  let u (k : Fin F.n) := nativeD5OriginalKappaWindowFreeTopUnit K c i hi Iσ F.n k
  let rP := nativeActualSectionsRestriction Wσ V hV P
  let rL := nativeActualSectionsRestriction Wσ V hV L
  let coeff (k : Fin F.n) : chartRing V := nativeD5OriginalKappaWindowInsideCoordinate K c i hi Iσ F.n V hV k y
  let f : op Wσ ⟶ op V := (homOfLE hV).op
  have hread (k : Fin F.n) :
      rL (nativeD5OriginalKappaSameULocalTopUnit K U c i hi pt s hs k) = bV (rP (u k)) :=
    (PresheafOfModules.naturality_apply b.val f (u k)).symm
  have expand : (∑ k : Fin F.n, coeff k • rP (u k)) = y :=
    nativeD5OriginalKappaWindowFreeTopUnit_expansion K c i hi Iσ F.n V hV y
  have hsplit : bV y = x :=
    congrArg (fun g : L ⟶ L => g.val.app (op V) x) (nativeActualModuleFixedInclusion_split e he)
  change (∑ k : Fin F.n, coeff k • rL (nativeD5OriginalKappaSameULocalTopUnit K U c i hi pt s hs k)) = x
  calc
    _ = ∑ k : Fin F.n, coeff k • bV (rP (u k)) :=
      Finset.sum_congr rfl (fun k _ => congrArg (fun z : chartSections V L => coeff k • z) (hread k))
    _ = ∑ k : Fin F.n, bV (coeff k • rP (u k)) :=
      Finset.sum_congr rfl (fun k _ => (bV.map_smul (coeff k) (rP (u k))).symm)
    _ = bV (∑ k : Fin F.n, coeff k • rP (u k)) := (map_sum bV _ _).symm
    _ = bV y := congrArg (fun z : chartSections V P => bV z) expand
    _ = _ := hsplit

#print axioms nativeD5OriginalKappaSameULocalTopUnit
#print axioms nativeD5OriginalKappaSameULocalTopUnit_expansion
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
