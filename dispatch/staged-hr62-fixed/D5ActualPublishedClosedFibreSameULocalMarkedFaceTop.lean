import D5ActualPublishedClosedFibreSameULocalFaceChangeRead
import D5ActualPublishedClosedFibreSameULocalMarkedTopRead
import D5ActualPublishedClosedFibreStructureMeetFaceRead

/-! Both native extending-mark face squares hold on restrictions of
top sections of the literal larger face. The comparison uses the
same checked old j,p and the actual rho and beta arrows. It is not
a claim of global sheaf descent. -/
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
variable (D : NativeActualOriginalKarMarkedChoice U)

local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Iσ" => (s.image nativeD5SixChartIndex)
local notation "Iτ" => (t.image nativeD5SixChartIndex)
local notation "Wσ" => publishedClosedFibreFiniteOpen K c i hi Iσ
local notation "Wτ" => publishedClosedFibreFiniteOpen K c i hi Iτ
local notation "Aχ" => NativeD5OriginalKappaOldWindowRing K
local notation "Bχ" => NativeD5OriginalKappaFibreWindowRing K c i hi
local notation "Mχ" => NativeD5OriginalKappaOldWindowUSections K U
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
local notation "aσ" => nativeD5OriginalKappaWindowStructureInsideEquiv K c i hi Iσ
local notation "aτ" => nativeD5OriginalKappaWindowStructureInsideEquiv K c i hi Iτ
local notation "Θσ" => nativeD5OriginalKappaSameULocalModuleSectionEquiv K U c i hi pt s hs
local notation "Θτ" => nativeD5OriginalKappaSameULocalModuleSectionEquiv K U c i hi pt t ht

theorem nativeD5OriginalKappaSameULocalMarkedUnit_face_top (x : chartSections Wσ Cσ) :
    let l : Iσ ⊆ Iτ := Finset.image_subset_image h
    let hτ := actualPublishedKappaFiniteWindow_le K c i hi l
    let y := nativeActualSectionsRestriction Wσ Wτ hτ Cσ x
    let f := nativeActualMeetCoefficientFace hτ Oκ
    (jσ ≫ gκ).val.app (op Wτ) y = (f ≫ jτ).val.app (op Wτ) y := by
  let l : Iσ ⊆ Iτ := Finset.image_subset_image h
  let hτ := actualPublishedKappaFiniteWindow_le K c i hi l
  letI : Algebra (Aχ Iσ) (Bχ Iσ) := nativeD5OriginalKappaWindowAlgebra K c i hi Iσ
  letI : Algebra (Aχ Iτ) (Bχ Iτ) := nativeD5OriginalKappaWindowAlgebra K c i hi Iτ
  let η : op Wσ ⟶ op Wτ := (homOfLE hτ).op
  let y : chartSections Wτ Cσ := nativeActualSectionsRestriction Wσ Wτ hτ Cσ x
  let f : Cσ ⟶ Cτ := nativeActualMeetCoefficientFace hτ Oκ
  let z : chartSections Wσ Lσ := (jσ).val.app (op Wσ) x
  let r := nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U
  let β := nativeD5OriginalKappaFibreWindowRingRestrict K l c i hi
  let eI := nativeD5OriginalKappaFibreWindowStructureTensorEquiv K c i hi Iσ
  let eJ := nativeD5OriginalKappaFibreWindowStructureTensorEquiv K c i hi Iτ
  let jI := nativeD5OriginalKappaOldUMarkedTensorUnit c i hi D Iσ
  let jJ := nativeD5OriginalKappaOldUMarkedTensorUnit c i hi D Iτ
  have nat : (jσ).val.app (op Wτ) y = nativeActualSectionsRestriction Wσ Wτ hτ Lσ z :=
    PresheafOfModules.naturality_apply (jσ).val η x
  have scalar : aτ (f.val.app (op Wτ) y) = β (aσ x) :=
    nativeD5OriginalKappaStructureMeetFace_top K c i hi l x
  change (gκ).val.app (op Wτ) ((jσ).val.app (op Wτ) y) = (jτ).val.app (op Wτ) (f.val.app (op Wτ) y)
  apply (Θτ).injective
  calc
    _ = Θτ ((gκ).val.app (op Wτ) (nativeActualSectionsRestriction Wσ Wτ hτ Lσ z)) :=
      congrArg (fun w : chartSections Wτ Lσ => Θτ ((gκ).val.app (op Wτ) w)) nat
    _ = r (Θσ z) := nativeD5OriginalKappaSameULocalFaceChangeHom_reads_original K U c i hi pt s t hs ht h z
    _ = r (jI (eI.symm (aσ x))) :=
      congrArg (fun w : Bχ Iσ ⊗[Aχ Iσ] Mχ Iσ => r w)
        (nativeD5OriginalKappaSameULocalMarkedUnit_top K U c i hi pt s hs D x)
    _ = jJ (eJ.symm (β (aσ x))) :=
      nativeD5OriginalKappaFibreMarkedUnit_onStructureSections_face l c i hi D (aσ x)
    _ = jJ (eJ.symm (aτ (f.val.app (op Wτ) y))) :=
      congrArg (fun w : Bχ Iτ => jJ (eJ.symm w)) scalar.symm
    _ = _ := (nativeD5OriginalKappaSameULocalMarkedUnit_top K U c i hi pt t ht D (f.val.app (op Wτ) y)).symm

theorem nativeD5OriginalKappaSameULocalMarkedProjection_face_top (x : chartSections Wσ Lσ) :
    let l : Iσ ⊆ Iτ := Finset.image_subset_image h
    let hτ := actualPublishedKappaFiniteWindow_le K c i hi l
    let y := nativeActualSectionsRestriction Wσ Wτ hτ Lσ x
    let f := nativeActualMeetCoefficientFace hτ Oκ
    (gκ ≫ pτ).val.app (op Wτ) y = (pσ ≫ f).val.app (op Wτ) y := by
  let l : Iσ ⊆ Iτ := Finset.image_subset_image h
  let hτ := actualPublishedKappaFiniteWindow_le K c i hi l
  letI : Algebra (Aχ Iσ) (Bχ Iσ) := nativeD5OriginalKappaWindowAlgebra K c i hi Iσ
  letI : Algebra (Aχ Iτ) (Bχ Iτ) := nativeD5OriginalKappaWindowAlgebra K c i hi Iτ
  let η : op Wσ ⟶ op Wτ := (homOfLE hτ).op
  let y : chartSections Wτ Lσ := nativeActualSectionsRestriction Wσ Wτ hτ Lσ x
  let f : Cσ ⟶ Cτ := nativeActualMeetCoefficientFace hτ Oκ
  let z : chartSections Wσ Cσ := (pσ).val.app (op Wσ) x
  let r := nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U
  let β := nativeD5OriginalKappaFibreWindowRingRestrict K l c i hi
  let eI := nativeD5OriginalKappaFibreWindowStructureTensorEquiv K c i hi Iσ
  let eJ := nativeD5OriginalKappaFibreWindowStructureTensorEquiv K c i hi Iτ
  let pI := nativeD5OriginalKappaOldUMarkedTensorProjection c i hi D Iσ
  let pJ := nativeD5OriginalKappaOldUMarkedTensorProjection c i hi D Iτ
  have nat : (pσ).val.app (op Wτ) y = nativeActualSectionsRestriction Wσ Wτ hτ Cσ z :=
    PresheafOfModules.naturality_apply (pσ).val η x
  have scalar :
      aτ (f.val.app (op Wτ) (nativeActualSectionsRestriction Wσ Wτ hτ Cσ z)) = β (aσ z) :=
    nativeD5OriginalKappaStructureMeetFace_top K c i hi l z
  change (pτ).val.app (op Wτ) ((gκ).val.app (op Wτ) y) =
    f.val.app (op Wτ) ((pσ).val.app (op Wτ) y)
  apply (aτ).injective
  calc
    _ = eJ (pJ (Θτ ((gκ).val.app (op Wτ) y))) :=
      nativeD5OriginalKappaSameULocalMarkedProjection_top K U c i hi pt t ht D ((gκ).val.app (op Wτ) y)
    _ = eJ (pJ (r (Θσ x))) :=
      congrArg (fun w : Bχ Iτ ⊗[Aχ Iτ] Mχ Iτ => eJ (pJ w))
        (nativeD5OriginalKappaSameULocalFaceChangeHom_reads_original K U c i hi pt s t hs ht h x)
    _ = β (eI (pI (Θσ x))) :=
      nativeD5OriginalKappaFibreMarkedProjection_onStructureSections_face l c i hi D (Θσ x)
    _ = β (aσ z) :=
      congrArg β (nativeD5OriginalKappaSameULocalMarkedProjection_top K U c i hi pt s hs D x).symm
    _ = aτ (f.val.app (op Wτ) (nativeActualSectionsRestriction Wσ Wτ hτ Cσ z)) := scalar.symm
    _ = _ := congrArg (fun w : chartSections Wτ Cσ => aτ (f.val.app (op Wτ) w)) nat.symm

#print axioms nativeD5OriginalKappaSameULocalMarkedUnit_face_top
#print axioms nativeD5OriginalKappaSameULocalMarkedProjection_face_top
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
