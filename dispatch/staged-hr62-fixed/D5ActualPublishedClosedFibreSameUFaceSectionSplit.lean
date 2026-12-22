import D5ActualPublishedClosedFibreSameUFaceInclusionLift
import D5ActualPublishedClosedFibreSameUFaceProjectionLift
import D5ActualPublishedClosedFibreSameUFaceRestrictionSpan

/-! Over the smaller ring, the lifted inclusion and projection still
split the same U. It suffices to test on the genuine restriction
image, which spans by the actual overlap tensor equivalence. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedNamedFibre
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)
variable (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable {s t : Finset (Fin 6)} (hs : s.Nonempty) (h : s ⊆ t)
local notation "Aχ" => NativeD5OriginalKappaOldWindowRing K
local notation "Bχ" => NativeD5OriginalKappaFibreWindowRing K c i hi
local notation "Mχ" => NativeD5OriginalKappaOldWindowUSections K U
local notation "Fχ" => nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt

theorem nativeD5OriginalKappaSameUFaceProjectionInclusion_split :
    let J := t.image nativeD5SixChartIndex
    letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
    (nativeD5OriginalKappaSameUFaceProjectionLift K U c i hi pt hs h).comp
      (nativeD5OriginalKappaSameUFaceInclusionLift K U c i hi pt hs h).val = LinearMap.id := by
  let I := s.image nativeD5SixChartIndex
  let J := t.image nativeD5SixChartIndex
  let l : I ⊆ J := Finset.image_subset_image h
  let B := Bχ I
  let D := Bχ J
  letI : Algebra (Aχ I) B := nativeD5OriginalKappaWindowAlgebra K c i hi I
  letI : Algebra (Aχ J) D := nativeD5OriginalKappaWindowAlgebra K c i hi J
  let N := B ⊗[Aχ I] Mχ I
  let M := D ⊗[Aχ J] Mχ J
  let S := Fχ s hs
  let r : N → M := fun x => nativeD5OriginalKappaOldUWindowTensorRestrict K l c i hi U x
  let a := nativeD5OriginalKappaSameUFaceInclusionLift K U c i hi pt hs h
  let b : (Fin S.n → D) →ₗ[D] M := nativeD5OriginalKappaSameUFaceProjectionLift K U c i hi pt hs h
  have hr (x : N) : b (a.val (r x)) = r x :=
    (congrArg (fun z : Fin S.n → D => b z) (a.property x)).trans
      ((nativeD5OriginalKappaSameUFaceProjectionLift_reads K U c i hi pt hs h (S.inclusion x)).trans
        (congrArg r (DFunLike.congr_fun S.split x)))
  let q : M →ₗ[D] M := b.comp a.val - LinearMap.id
  have hk : Set.range r ⊆ LinearMap.ker q := by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hr x))
  have hspan : Submodule.span D (Set.range r) = ⊤ :=
    nativeD5OriginalKappaSameU_faceRestriction_span K U c i hi pt hs h
  have all : (⊤ : Submodule D M) ≤ LinearMap.ker q :=
    hspan ▸ Submodule.span_le.mpr hk
  apply LinearMap.ext
  intro y
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (all (Submodule.mem_top (x := y))))

def nativeD5OriginalKappaSameUFaceSectionSplit :
    let J := t.image nativeD5SixChartIndex
    letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
    NativeActualFibreWindowFreeSectionSplit (Bχ J) (Bχ J ⊗[Aχ J] Mχ J) :=
  let J := t.image nativeD5SixChartIndex
  letI : Algebra (Aχ J) (Bχ J) := nativeD5OriginalKappaWindowAlgebra K c i hi J
  { n := (Fχ s hs).n
    inclusion := (nativeD5OriginalKappaSameUFaceInclusionLift K U c i hi pt hs h).val
    projection := nativeD5OriginalKappaSameUFaceProjectionLift K U c i hi pt hs h
    split := nativeD5OriginalKappaSameUFaceProjectionInclusion_split K U c i hi pt hs h }

#print axioms nativeD5OriginalKappaSameUFaceProjectionInclusion_split
#print axioms nativeD5OriginalKappaSameUFaceSectionSplit
end HigherReconstruction.D5ActualAffine
end
