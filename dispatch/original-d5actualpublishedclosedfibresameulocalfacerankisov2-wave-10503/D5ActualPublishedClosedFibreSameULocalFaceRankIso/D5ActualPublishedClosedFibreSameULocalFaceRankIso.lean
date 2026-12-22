import D5ActualPublishedClosedFibreSameULocalFaceTransport
import D5ActualPublishedClosedFibreSameUFaceSectionSplitMatrix
import D5ActualPublishedClosedFibreWindowRectangularHomComp
import D5ActualFibreWindowFreeSectionSplitRectangular
import D5ActualModuleFixedSummandCompareRanks

/-! On the literal smaller fibre window, turn the transported
original-rank kernel into the independently chosen target-rank
kernel of the same old U. The actual rectangular maps have the
two exact original projector composites; no ranks are identified. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GenericDoubleRoot Weyl Singular HROriginalKMIndependentOldRawAtlas
open HigherReconstruction.D5ActualAffine
open scoped TensorProduct BigOperators
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)
variable (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable (s t : Finset (Fin 6)) (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t)

local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Iσ" => (s.image nativeD5SixChartIndex)
local notation "Iτ" => (t.image nativeD5SixChartIndex)
local notation "Wτ" => publishedClosedFibreFiniteOpen K c i hi Iτ
local notation "Aχ" => NativeD5OriginalKappaOldWindowRing K
local notation "Bχ" => NativeD5OriginalKappaFibreWindowRing K c i hi
local notation "Fσ" => nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt s hs
local notation "Fτ" => nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt t ht
local notation "Lτ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt t ht
local notation "Eσ" => nativeD5OriginalKappaSameULocalFaceProjector K U c i hi pt s t hs h
local notation "Eτ" => nativeD5OriginalKappaSameULocalProjector K U c i hi pt t ht

def nativeD5OriginalKappaSameULocalFaceRectangularHom :
    nativeD5OriginalKappaWindowFreeSheaf K c i hi Iτ (Fσ).n ⟶
      nativeD5OriginalKappaWindowFreeSheaf K c i hi Iτ (Fτ).n :=
  letI : Algebra (Aχ Iτ) (Bχ Iτ) := nativeD5OriginalKappaWindowAlgebra K c i hi Iτ
  let S := nativeD5OriginalKappaSameUFaceSectionSplit K U c i hi pt hs h
  nativeD5OriginalKappaWindowRectangularHom K c i hi Iτ (S.rectTo Fτ)

def nativeD5OriginalKappaSameULocalFaceRankIso :
    {f : nativeActualModuleFixedSummand Eσ ≅ Lτ //
      f.hom ≫ nativeActualModuleFixedInclusion Eτ =
        nativeActualModuleFixedInclusion Eσ ≫
          nativeD5OriginalKappaSameULocalFaceRectangularHom K U c i hi pt s t hs ht h} := by
  let X := Xκ
  letI : Algebra (Aχ Iτ) (Bχ Iτ) := nativeD5OriginalKappaWindowAlgebra K c i hi Iτ
  let S := nativeD5OriginalKappaSameUFaceSectionSplit K U c i hi pt hs h
  let T := Fτ
  let P : X.Modules := nativeD5OriginalKappaWindowFreeSheaf K c i hi Iτ S.n
  let Q : X.Modules := nativeD5OriginalKappaWindowFreeSheaf K c i hi Iτ T.n
  let e : P ⟶ P := Eσ
  let f : Q ⟶ Q := Eτ
  let a : P ⟶ Q := nativeD5OriginalKappaSameULocalFaceRectangularHom K U c i hi pt s t hs ht h
  let b : Q ⟶ P := nativeD5OriginalKappaWindowRectangularHom K c i hi Iτ (T.rectTo S)
  let Φ := nativeD5OriginalKappaWindowMatrixEnd K c i hi Iτ S.n
  let l : Iσ ⊆ Iτ := Finset.image_subset_image h
  let β : Bχ Iσ →+* Bχ Iτ := nativeD5OriginalKappaFibreWindowRingRestrict K l c i hi
  have hmatrix : S.scalarMatrix = fun j k => β ((Fσ).scalarMatrix j k) := by
    funext j k
    exact nativeD5OriginalKappaSameUFaceSectionSplit_matrix K U c i hi pt hs h j k
  have hS : Φ S.scalarMatrix = e := congrArg (fun E : Fin S.n → Fin S.n → Bχ Iτ => Φ E) hmatrix
  have he : e ≫ e = e := by
    rw [← hS]
    exact nativeD5OriginalKappaWindowMatrixEnd_idempotent K c i hi Iτ S.n S.scalarMatrix
      S.scalarMatrix_idempotent
  have hf : f ≫ f = f := nativeD5OriginalKappaSameULocalProjector_idempotent K U c i hi pt t ht
  have ab : a ≫ b = e := by
    calc
      _ = nativeD5OriginalKappaWindowRectangularHom K c i hi Iτ
          (fun j k => ∑ v : Fin T.n, T.rectTo S j v * S.rectTo T v k) :=
        nativeD5OriginalKappaWindowRectangularHom_comp K c i hi Iτ (S.rectTo T) (T.rectTo S)
      _ = nativeD5OriginalKappaWindowRectangularHom K c i hi Iτ S.scalarMatrix :=
        congrArg (fun E : Fin S.n → Fin S.n → Bχ Iτ =>
          nativeD5OriginalKappaWindowRectangularHom K c i hi Iτ E)
          (funext fun j => funext (S.rectTo_roundtrip T j))
      _ = _ := (nativeD5OriginalKappaWindowRectangularHom_square K c i hi Iτ S.scalarMatrix).trans hS
  have ba : b ≫ a = f := by
    calc
      _ = nativeD5OriginalKappaWindowRectangularHom K c i hi Iτ
          (fun j k => ∑ v : Fin S.n, S.rectTo T j v * T.rectTo S v k) :=
        nativeD5OriginalKappaWindowRectangularHom_comp K c i hi Iτ (T.rectTo S) (S.rectTo T)
      _ = nativeD5OriginalKappaWindowRectangularHom K c i hi Iτ T.scalarMatrix :=
        congrArg (fun E : Fin T.n → Fin T.n → Bχ Iτ =>
          nativeD5OriginalKappaWindowRectangularHom K c i hi Iτ E)
          (funext fun j => funext (T.rectTo_roundtrip S j))
      _ = _ := nativeD5OriginalKappaWindowRectangularHom_square K c i hi Iτ T.scalarMatrix
  exact nativeActualModuleFixedSummandCompareRanks a b e f he hf ab ba

def nativeD5OriginalKappaSameULocalFaceIso :
    nativeActualMeetCoefficientSheaf Wτ (nativeD5OriginalKappaSameULocalModule K U c i hi pt s hs)
      ≅ Lτ :=
  (nativeD5OriginalKappaSameULocalFaceTransport K U c i hi pt s t hs h).val.trans
    (nativeD5OriginalKappaSameULocalFaceRankIso K U c i hi pt s t hs ht h).val

#print axioms nativeD5OriginalKappaSameULocalFaceRectangularHom
#print axioms nativeD5OriginalKappaSameULocalFaceRankIso
#print axioms nativeD5OriginalKappaSameULocalFaceIso
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
