import D5ActualPublishedClosedFibreSameULocalOldSectionUnit
import D5ActualPublishedClosedFibreSameULocalFaceChangeRead

/-! The actual old U section units commute with the genuine native
fibre face arrows, using the actual old restriction and the literal
base-change image of a tensor with first factor one. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory Opposite
open GenericDoubleRoot Weyl Singular HROriginalKMIndependentOldRawAtlas
open HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)
variable (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable (s t : Finset (Fin 6)) (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t)
local notation "Iσ" => (s.image nativeD5SixChartIndex)
local notation "Iτ" => (t.image nativeD5SixChartIndex)
local notation "Wσ" => publishedClosedFibreFiniteOpen K c i hi Iσ
local notation "Wτ" => publishedClosedFibreFiniteOpen K c i hi Iτ
local notation "Aχ" => NativeD5OriginalKappaOldWindowRing K
local notation "Bχ" => NativeD5OriginalKappaFibreWindowRing K c i hi
local notation "Mχ" => NativeD5OriginalKappaOldWindowUSections K U
local notation "Lσ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt s hs
local notation "Lτ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt t ht
local notation "ησ" => nativeD5OriginalKappaSameULocalOldSectionUnit K U c i hi pt s hs
local notation "ητ" => nativeD5OriginalKappaSameULocalOldSectionUnit K U c i hi pt t ht
local notation "Θσ" => nativeD5OriginalKappaSameULocalModuleSectionEquiv K U c i hi pt s hs
local notation "Θτ" => nativeD5OriginalKappaSameULocalModuleSectionEquiv K U c i hi pt t ht

theorem nativeD5OriginalKappaSameULocalOldSectionUnit_face (x : Mχ Iσ) :
    let l : Iσ ⊆ Iτ := Finset.image_subset_image h
    let hτ := actualPublishedKappaFiniteWindow_le K c i hi l
    let g := nativeD5OriginalKappaSameULocalFaceChangeHom K U c i hi pt s t hs ht h
    g.val.app (op Wτ) (nativeActualSectionsRestriction Wσ Wτ hτ Lσ (ησ x)) =
      ητ (nativeD5OriginalKappaOldWindowModuleRestrict K l U x) := by
  let l : Iσ ⊆ Iτ := Finset.image_subset_image h
  let hτ := actualPublishedKappaFiniteWindow_le K c i hi l
  letI : Algebra (Aχ Iσ) (Bχ Iσ) := nativeD5OriginalKappaWindowAlgebra K c i hi Iσ
  letI : Algebra (Aχ Iτ) (Bχ Iτ) := nativeD5OriginalKappaWindowAlgebra K c i hi Iτ
  let g := nativeD5OriginalKappaSameULocalFaceChangeHom K U c i hi pt s t hs ht h
  let r := nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U
  let r₀ := nativeD5OriginalKappaOldWindowModuleRestrict K l U
  let β := nativeD5OriginalKappaFibreWindowRingRestrict K l c i hi
  let y : chartSections Wσ Lσ := ησ x
  let z : chartSections Wτ Lτ := g.val.app (op Wτ) (nativeActualSectionsRestriction Wσ Wτ hτ Lσ y)
  have hy : Θσ y = (1 : Bχ Iσ) ⊗ₜ[Aχ Iσ] x :=
    (congrArg Θσ (nativeD5OriginalKappaSameULocalOldSectionUnit_reads K U c i hi pt s hs x)).trans
      ((Θσ).apply_symm_apply ((1 : Bχ Iσ) ⊗ₜ[Aχ Iσ] x))
  have htgt : Θτ (ητ (r₀ x)) = (1 : Bχ Iτ) ⊗ₜ[Aχ Iτ] r₀ x :=
    (congrArg Θτ (nativeD5OriginalKappaSameULocalOldSectionUnit_reads K U c i hi pt t ht (r₀ x))).trans
      ((Θτ).apply_symm_apply ((1 : Bχ Iτ) ⊗ₜ[Aχ Iτ] r₀ x))
  change z = ητ (r₀ x)
  apply (Θτ).injective
  calc
    _ = r (Θσ y) := nativeD5OriginalKappaSameULocalFaceChangeHom_reads_original K U c i hi pt s t hs ht h y
    _ = r ((1 : Bχ Iσ) ⊗ₜ[Aχ Iσ] x) := congrArg (fun w : Bχ Iσ ⊗[Aχ Iσ] Mχ Iσ => r w) hy
    _ = β (1 : Bχ Iσ) ⊗ₜ[Aχ Iτ] r₀ x :=
      nativeD5OriginalKappaOldUWindowTensorRestrict_tmul K l c i hi U 1 x
    _ = (1 : Bχ Iτ) ⊗ₜ[Aχ Iτ] r₀ x :=
      congrArg (fun b : Bχ Iτ => b ⊗ₜ[Aχ Iτ] r₀ x) (map_one β)
    _ = _ := htgt.symm

#print axioms nativeD5OriginalKappaSameULocalOldSectionUnit_face
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
