import D5ActualPublishedClosedFibreSameULocalHomInsideExt
import D5ActualPublishedClosedFibreSameULocalTopUnitExpansion

/-! A native map between the actual local kernels at nested original
faces is detected by its values on restrictions of the larger
face's top sections to the smaller face. The original projected
unit sections and the genuine target split prove this criterion. -/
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
variable (s t : Finset (Fin 6)) (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t)
local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Iσ" => (s.image nativeD5SixChartIndex)
local notation "Iτ" => (t.image nativeD5SixChartIndex)
local notation "Wσ" => publishedClosedFibreFiniteOpen K c i hi Iσ
local notation "Wτ" => publishedClosedFibreFiniteOpen K c i hi Iτ
local notation "Fσ" => nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt s hs
local notation "Lσ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt s hs
local notation "Lτ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt t ht

theorem nativeD5OriginalKappaSameULocalHom_ext_restrictedTop
    {f g : Lσ ⟶ Lτ}
    (read : ∀ x : chartSections Wσ Lσ,
      let l : Iσ ⊆ Iτ := Finset.image_subset_image h
      let hτ := actualPublishedKappaFiniteWindow_le K c i hi l
      let y := nativeActualSectionsRestriction Wσ Wτ hτ Lσ x
      f.val.app (op Wτ) y = g.val.app (op Wτ) y) : f = g := by
  apply nativeD5OriginalKappaSameULocal_hom_ext_inside K U c i hi pt t ht
  intro V hV x
  let l : Iσ ⊆ Iτ := Finset.image_subset_image h
  let hτ := actualPublishedKappaFiniteWindow_le K c i hi l
  let hσ := hV.trans hτ
  let rτ := nativeActualSectionsRestriction Wσ Wτ hτ Lσ
  let rσ := nativeActualSectionsRestriction Wσ V hσ Lσ
  let r := nativeActualSectionsRestriction Wτ V hV Lσ
  let ρ := nativeActualSectionsRestriction Wτ V hV Lτ
  let η : op Wτ ⟶ op V := (homOfLE hV).op
  let fV : chartSections V Lσ →ₗ[chartRing V] chartSections V Lτ := (f.val.app (op V)).hom
  let gV : chartSections V Lσ →ₗ[chartRing V] chartSections V Lτ := (g.val.app (op V)).hom
  have htop (y : chartSections Wσ Lσ) : fV (rσ y) = gV (rσ y) := by
    have path : rσ y = r (rτ y) :=
      nativeActualSectionsRestriction_comp_apply Wσ Wτ V hτ hV Lσ y
    calc
      _ = fV (r (rτ y)) := congrArg (fun z : chartSections V Lσ => fV z) path
      _ = ρ (f.val.app (op Wτ) (rτ y)) := PresheafOfModules.naturality_apply f.val η (rτ y)
      _ = ρ (g.val.app (op Wτ) (rτ y)) :=
        congrArg (fun z : chartSections Wτ Lτ => ρ z) (read y)
      _ = gV (r (rτ y)) := (PresheafOfModules.naturality_apply g.val η (rτ y)).symm
      _ = _ := congrArg (fun z : chartSections V Lσ => gV z) path.symm
  let F := Fσ
  let z (k : Fin F.n) := nativeD5OriginalKappaSameULocalTopUnit K U c i hi pt s hs k
  let coeff (k : Fin F.n) : chartRing V :=
    nativeD5OriginalKappaSameUKernelInsideCoordinate K U c i hi pt s hs k V hσ x
  have expand : (∑ k : Fin F.n, coeff k • rσ (z k)) = x :=
    nativeD5OriginalKappaSameULocalTopUnit_expansion K U c i hi pt s hs V hσ x
  change fV x = gV x
  calc
    _ = fV (∑ k : Fin F.n, coeff k • rσ (z k)) :=
      congrArg (fun w : chartSections V Lσ => fV w) expand.symm
    _ = ∑ k : Fin F.n, fV (coeff k • rσ (z k)) := map_sum fV _ _
    _ = ∑ k : Fin F.n, gV (coeff k • rσ (z k)) := by
      apply Finset.sum_congr rfl
      intro k _
      exact (fV.map_smul (coeff k) (rσ (z k))).trans
        ((congrArg (fun w : chartSections V Lτ => coeff k • w) (htop (z k))).trans
          (gV.map_smul (coeff k) (rσ (z k))).symm)
    _ = gV (∑ k : Fin F.n, coeff k • rσ (z k)) := (map_sum gV _ _).symm
    _ = _ := congrArg (fun w : chartSections V Lσ => gV w) expand

#print axioms nativeD5OriginalKappaSameULocalHom_ext_restrictedTop
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
