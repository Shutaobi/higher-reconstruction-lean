import D5ActualPublishedClosedFibreSameULocalMarkedFaceTop
import D5ActualPublishedClosedFibreSameULocalHomRestrictedTopExt

/-! The original extending mark commutes as a native sheaf morphism
with the actual same-U fibre transition. The unit and projection
squares on restricted top sections are detected on all opens by
the same-U kernel detector, using only the genuine split O mark. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory Opposite
open GenericDoubleRoot Weyl Singular HROriginalKMIndependentOldRawAtlas
open HigherReconstruction.D5ActualAffine
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)
variable (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable (s t : Finset (Fin 6)) (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t)
variable (D : NativeActualOriginalKarMarkedChoice U)

local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Iσ" => (s.image nativeD5SixChartIndex)
local notation "Iτ" => (t.image nativeD5SixChartIndex)
local notation "Wσ" => publishedClosedFibreFiniteOpen K c i hi Iσ
local notation "Wτ" => publishedClosedFibreFiniteOpen K c i hi Iτ
local notation "Oκ" => nativeStructureModule Xκ
local notation "Cσ" => nativeActualMeetCoefficientSheaf Wσ Oκ
local notation "Cτ" => nativeActualMeetCoefficientSheaf Wτ Oκ
local notation "Lσ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt s hs
local notation "Lτ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt t ht
local notation "jσ" => nativeD5OriginalKappaSameULocalMarkedUnit K U c i hi pt s hs D
local notation "jτ" => nativeD5OriginalKappaSameULocalMarkedUnit K U c i hi pt t ht D
local notation "pσ" => nativeD5OriginalKappaSameULocalMarkedProjection K U c i hi pt s hs D
local notation "pτ" => nativeD5OriginalKappaSameULocalMarkedProjection K U c i hi pt t ht D
local notation "gκ" => nativeD5OriginalKappaSameULocalFaceChangeHom K U c i hi pt s t hs ht h

theorem nativeD5OriginalKappaSameULocalMarkedUnit_face :
    let l : Iσ ⊆ Iτ := Finset.image_subset_image h
    let hτ := actualPublishedKappaFiniteWindow_le K c i hi l
    let f := nativeActualMeetCoefficientFace hτ Oκ
    jσ ≫ gκ = f ≫ jτ := by
  let l : Iσ ⊆ Iτ := Finset.image_subset_image h
  let hτ := actualPublishedKappaFiniteWindow_le K c i hi l
  let f : Cσ ⟶ Cτ := nativeActualMeetCoefficientFace hτ Oκ
  let a : Cσ ⟶ Lτ := jσ ≫ gκ
  let b : Cσ ⟶ Lτ := f ≫ jτ
  let p : Lσ ⟶ Cσ := pσ
  let j : Cσ ⟶ Lσ := jσ
  have hsplit : j ≫ p = 𝟙 Cσ := nativeD5OriginalKappaSameULocalMarked_split K U c i hi pt s hs D
  have hpre : p ≫ a = p ≫ b := by
    apply nativeD5OriginalKappaSameULocalHom_ext_restrictedTop K U c i hi pt s t hs ht h
    intro x
    let y := nativeActualSectionsRestriction Wσ Wτ hτ Lσ x
    let z := p.val.app (op Wσ) x
    let w := nativeActualSectionsRestriction Wσ Wτ hτ Cσ z
    let η : op Wσ ⟶ op Wτ := (homOfLE hτ).op
    have nat : p.val.app (op Wτ) y = w := PresheafOfModules.naturality_apply p.val η x
    change a.val.app (op Wτ) (p.val.app (op Wτ) y) =
      b.val.app (op Wτ) (p.val.app (op Wτ) y)
    calc
      _ = a.val.app (op Wτ) w := congrArg (fun q : chartSections Wτ Cσ => a.val.app (op Wτ) q) nat
      _ = b.val.app (op Wτ) w := nativeD5OriginalKappaSameULocalMarkedUnit_face_top K U c i hi pt s t hs ht h D z
      _ = _ := congrArg (fun q : chartSections Wτ Cσ => b.val.app (op Wτ) q) nat.symm
  change a = b
  have eq : (j ≫ p) ≫ a = (j ≫ p) ≫ b := by
    simpa only [Category.assoc] using congrArg (fun q : Lσ ⟶ Lτ => j ≫ q) hpre
  simpa only [hsplit, Category.id_comp] using eq

theorem nativeD5OriginalKappaSameULocalMarkedProjection_face :
    let l : Iσ ⊆ Iτ := Finset.image_subset_image h
    let hτ := actualPublishedKappaFiniteWindow_le K c i hi l
    let f := nativeActualMeetCoefficientFace hτ Oκ
    gκ ≫ pτ = pσ ≫ f := by
  let l : Iσ ⊆ Iτ := Finset.image_subset_image h
  let hτ := actualPublishedKappaFiniteWindow_le K c i hi l
  let f : Cσ ⟶ Cτ := nativeActualMeetCoefficientFace hτ Oκ
  let a : Lσ ⟶ Cτ := gκ ≫ pτ
  let b : Lσ ⟶ Cτ := pσ ≫ f
  let j : Cτ ⟶ Lτ := jτ
  let p : Lτ ⟶ Cτ := pτ
  have hsplit : j ≫ p = 𝟙 Cτ := nativeD5OriginalKappaSameULocalMarked_split K U c i hi pt t ht D
  have hpost : a ≫ j = b ≫ j := by
    apply nativeD5OriginalKappaSameULocalHom_ext_restrictedTop K U c i hi pt s t hs ht h
    intro x
    exact congrArg (fun z : chartSections Wτ Cτ => j.val.app (op Wτ) z)
      (nativeD5OriginalKappaSameULocalMarkedProjection_face_top K U c i hi pt s t hs ht h D x)
  change a = b
  have eq : a ≫ (j ≫ p) = b ≫ (j ≫ p) := by
    simpa only [Category.assoc] using congrArg (fun q : Lσ ⟶ Lτ => q ≫ p) hpost
  simpa only [hsplit, Category.comp_id] using eq

theorem nativeD5OriginalKappaSameULocalMarkedProjector_face :
    nativeD5OriginalKappaSameULocalMarkedProjector K U c i hi pt s hs D ≫ gκ =
      gκ ≫ nativeD5OriginalKappaSameULocalMarkedProjector K U c i hi pt t ht D := by
  let l : Iσ ⊆ Iτ := Finset.image_subset_image h
  let hτ := actualPublishedKappaFiniteWindow_le K c i hi l
  let f : Cσ ⟶ Cτ := nativeActualMeetCoefficientFace hτ Oκ
  have hunit : jσ ≫ gκ = f ≫ jτ :=
    nativeD5OriginalKappaSameULocalMarkedUnit_face K U c i hi pt s t hs ht h D
  have hproj : gκ ≫ pτ = pσ ≫ f :=
    nativeD5OriginalKappaSameULocalMarkedProjection_face K U c i hi pt s t hs ht h D
  change (pσ ≫ jσ) ≫ gκ = gκ ≫ (pτ ≫ jτ)
  calc
    _ = pσ ≫ (jσ ≫ gκ) := Category.assoc _ _ _
    _ = pσ ≫ (f ≫ jτ) := congrArg (fun q : Cσ ⟶ Lτ => pσ ≫ q) hunit
    _ = (pσ ≫ f) ≫ jτ := (Category.assoc _ _ _).symm
    _ = (gκ ≫ pτ) ≫ jτ := congrArg (fun q : Lσ ⟶ Cτ => q ≫ jτ) hproj.symm
    _ = _ := Category.assoc _ _ _

#print axioms nativeD5OriginalKappaSameULocalMarkedUnit_face
#print axioms nativeD5OriginalKappaSameULocalMarkedProjection_face
#print axioms nativeD5OriginalKappaSameULocalMarkedProjector_face
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
