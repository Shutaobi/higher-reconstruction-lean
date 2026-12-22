import D5ActualPublishedClosedFibreSameULocalFaceChangeRead
import D5ActualPublishedClosedFibreSameULocalHomRestrictedTopExt
import D5ActualPublishedClosedFibreSameOldUTensorTransition

/-! The actual native same-U fibre maps satisfy the cocycle on
successive original smaller windows. Their two evaluated reads
are exactly the two checked original tensor restrictions. The
source's genuine projected top generators and target's split
detect this equality of sheaf morphisms, not just of one section. -/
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
variable (s t v : Finset (Fin 6)) (hs : s.Nonempty) (ht : t.Nonempty) (hv : v.Nonempty)
local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Iσ" => (s.image nativeD5SixChartIndex)
local notation "Iτ" => (t.image nativeD5SixChartIndex)
local notation "Iυ" => (v.image nativeD5SixChartIndex)
local notation "Wσ" => publishedClosedFibreFiniteOpen K c i hi Iσ
local notation "Wτ" => publishedClosedFibreFiniteOpen K c i hi Iτ
local notation "Wυ" => publishedClosedFibreFiniteOpen K c i hi Iυ
local notation "Aχ" => NativeD5OriginalKappaOldWindowRing K
local notation "Bχ" => NativeD5OriginalKappaFibreWindowRing K c i hi
local notation "Mχ" => NativeD5OriginalKappaOldWindowUSections K U
local notation "Lχ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt
local notation "gχ" => nativeD5OriginalKappaSameULocalFaceChangeHom K U c i hi pt
local notation "eχ" => nativeD5OriginalKappaSameULocalModuleSectionEquiv K U c i hi pt

theorem nativeD5OriginalKappaSameULocalFaceChange_cocycle (h : s ⊆ t) (k : t ⊆ v) :
    gχ s t hs ht h ≫ gχ t v ht hv k = gχ s v hs hv (h.trans k) := by
  apply nativeD5OriginalKappaSameULocalHom_ext_restrictedTop K U c i hi pt s v hs hv (h.trans k)
  intro x
  let X := Xκ
  let S : X.Modules := Lχ s hs
  let T : X.Modules := Lχ t ht
  let V : X.Modules := Lχ v hv
  let l : Iσ ⊆ Iτ := Finset.image_subset_image h
  let m : Iτ ⊆ Iυ := Finset.image_subset_image k
  let hl := actualPublishedKappaFiniteWindow_le K c i hi l
  let hm := actualPublishedKappaFiniteWindow_le K c i hi m
  let hn := actualPublishedKappaFiniteWindow_le K c i hi (l.trans m)
  letI : Algebra (Aχ Iσ) (Bχ Iσ) := nativeD5OriginalKappaWindowAlgebra K c i hi Iσ
  letI : Algebra (Aχ Iτ) (Bχ Iτ) := nativeD5OriginalKappaWindowAlgebra K c i hi Iτ
  letI : Algebra (Aχ Iυ) (Bχ Iυ) := nativeD5OriginalKappaWindowAlgebra K c i hi Iυ
  let a : S ⟶ T := gχ s t hs ht h
  let b : T ⟶ V := gχ t v ht hv k
  let c₀ : S ⟶ V := gχ s v hs hv (h.trans k)
  let f : op Wτ ⟶ op Wυ := (homOfLE hm).op
  let y : chartSections Wτ S := nativeActualSectionsRestriction Wσ Wτ hl S x
  let z : chartSections Wτ T := a.val.app (op Wτ) y
  let y₀ : chartSections Wυ S := nativeActualSectionsRestriction Wσ Wυ hn S x
  let z₀ : chartSections Wυ T := nativeActualSectionsRestriction Wτ Wυ hm T z
  have path : y₀ = nativeActualSectionsRestriction Wτ Wυ hm S y :=
    nativeActualSectionsRestriction_comp_apply Wσ Wτ Wυ hl hm S x
  have nat : a.val.app (op Wυ) y₀ = z₀ :=
    (congrArg (fun w : chartSections Wυ S => a.val.app (op Wυ) w) path).trans
      (PresheafOfModules.naturality_apply a.val f y)
  let qσ := eχ s hs
  let qτ := eχ t ht
  let qυ := eχ v hv
  let d₁ := nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U
  let d₂ := nativeD5OriginalKappaOldUWindowTensorRestrict K m c i hi U
  let d := nativeD5OriginalKappaOldUWindowTensorRestrict K (l.trans m) c i hi U
  have first : qτ z = d₁ (qσ x) :=
    nativeD5OriginalKappaSameULocalFaceChangeHom_reads_original K U c i hi pt s t hs ht h x
  have second : qυ (b.val.app (op Wυ) z₀) = d₂ (qτ z) :=
    nativeD5OriginalKappaSameULocalFaceChangeHom_reads_original K U c i hi pt t v ht hv k z
  have direct : qυ (c₀.val.app (op Wυ) y₀) = d (qσ x) :=
    nativeD5OriginalKappaSameULocalFaceChangeHom_reads_original K U c i hi pt s v hs hv (h.trans k) x
  change b.val.app (op Wυ) (a.val.app (op Wυ) y₀) = c₀.val.app (op Wυ) y₀
  apply qυ.injective
  calc
    _ = qυ (b.val.app (op Wυ) z₀) :=
      congrArg (fun w : chartSections Wυ T => qυ (b.val.app (op Wυ) w)) nat
    _ = d₂ (qτ z) := second
    _ = d₂ (d₁ (qσ x)) :=
      congrArg (fun w : Bχ Iτ ⊗[Aχ Iτ] Mχ Iτ => d₂ w) first
    _ = d (qσ x) :=
      nativeD5OriginalKappaOldUWindowTensorRestrict_comp K c i hi U l m (qσ x)
    _ = _ := direct.symm

#print axioms nativeD5OriginalKappaSameULocalFaceChange_cocycle
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
