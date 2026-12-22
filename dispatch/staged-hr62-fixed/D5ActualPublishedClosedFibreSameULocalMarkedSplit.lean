import D5ActualPublishedClosedFibreSameULocalModule
import D5ActualPublishedClosedFibreSameULocalMarkCoefficients
import D5ActualPublishedClosedFibreWindowScalarColumnRowComp
import D5ActualModuleFixedSummandSplitTransport

/-! Install the actual original extending j,p on the native same-U
kernel of each literal fibre window. The marked fixed kernel is
its very structure meet sheaf, with the original marked inclusion.
There is no global sheaf descent hypothesis in these local objects. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GenericDoubleRoot Weyl Singular HROriginalKMIndependentOldRawAtlas
open HigherReconstruction.D5ActualAffine
open scoped BigOperators
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)
variable (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable (s : Finset (Fin 6)) (hs : s.Nonempty) (D : NativeActualOriginalKarMarkedChoice U)
local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Iσ" => (s.image nativeD5SixChartIndex)
local notation "Wσ" => publishedClosedFibreFiniteOpen K c i hi Iσ
local notation "Bσ" => NativeD5OriginalKappaFibreWindowRing K c i hi Iσ
local notation "Fσ" => nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt s hs
local notation "Lσ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt s hs
local notation "eσ" => nativeD5OriginalKappaSameULocalProjector K U c i hi pt s hs
local notation "Oκ" => nativeStructureModule Xκ
local notation "Cσ" => nativeActualMeetCoefficientSheaf Wσ Oκ
local notation "vσ" => nativeD5OriginalKappaSameULocalMarkColumn K U c i hi pt s hs D
local notation "wσ" => nativeD5OriginalKappaSameULocalMarkRow K U c i hi pt s hs D

def nativeD5OriginalKappaSameULocalMarkedUnit : Cσ ⟶ Lσ :=
  nativeD5OriginalKappaWindowScalarColumn K c i hi Iσ (Fσ).n vσ ≫
    nativeActualModuleFixedProjection eσ (nativeD5OriginalKappaSameULocalProjector_idempotent K U c i hi pt s hs)

def nativeD5OriginalKappaSameULocalMarkedProjection : Lσ ⟶ Cσ :=
  nativeActualModuleFixedInclusion eσ ≫ nativeD5OriginalKappaWindowScalarRow K c i hi Iσ (Fσ).n wσ

theorem nativeD5OriginalKappaSameULocalMarked_split :
    nativeD5OriginalKappaSameULocalMarkedUnit K U c i hi pt s hs D ≫
      nativeD5OriginalKappaSameULocalMarkedProjection K U c i hi pt s hs D = 𝟙 Cσ := by
  let X := Xκ
  let C : X.Modules := Cσ
  let L : X.Modules := Lσ
  let F := Fσ
  let P : X.Modules := nativeD5OriginalKappaWindowFreeSheaf K c i hi Iσ F.n
  let e : P ⟶ P := eσ
  have he : e ≫ e = e := nativeD5OriginalKappaSameULocalProjector_idempotent K U c i hi pt s hs
  let a : L ⟶ P := nativeActualModuleFixedInclusion e
  let b : P ⟶ L := nativeActualModuleFixedProjection e he
  let col := nativeD5OriginalKappaWindowScalarColumn K c i hi Iσ F.n
  let j : C ⟶ P := col vσ
  let p : P ⟶ C := nativeD5OriginalKappaWindowScalarRow K c i hi Iσ F.n wσ
  let σ : Bσ →+* End C := nativeActualMeetEndOpenScalarRingHom Wσ Oκ
  have hcol : j ≫ e = j :=
    (nativeD5OriginalKappaWindowScalarColumn_comp_matrix K c i hi Iσ F.n vσ F.scalarMatrix).trans
      (congrArg col (funext (nativeD5OriginalKappaSameULocalMarkColumn_fixed K U c i hi pt s hs D)))
  have hproj : b ≫ a = e := nativeActualModuleFixedProjection_projector e he
  change (j ≫ b) ≫ (a ≫ p) = 𝟙 C
  calc
    _ = j ≫ (b ≫ a) ≫ p := by simp only [Category.assoc]
    _ = (j ≫ e) ≫ p := by rw [hproj, Category.assoc]
    _ = j ≫ p := by rw [hcol]
    _ = σ (∑ k : Fin F.n, wσ k * vσ k) :=
      nativeD5OriginalKappaWindowScalarColumn_comp_row K c i hi Iσ F.n vσ wσ
    _ = _ := (congrArg (fun z : Bσ => σ z)
      (nativeD5OriginalKappaSameULocalMarkRowColumn K U c i hi pt s hs D)).trans σ.map_one

def nativeD5OriginalKappaSameULocalMarkedProjector : End Lσ :=
  nativeD5OriginalKappaSameULocalMarkedProjection K U c i hi pt s hs D ≫
    nativeD5OriginalKappaSameULocalMarkedUnit K U c i hi pt s hs D

def nativeD5OriginalKappaSameULocalMarkedFixedIso :
    let j := nativeD5OriginalKappaSameULocalMarkedUnit K U c i hi pt s hs D
    let e := nativeD5OriginalKappaSameULocalMarkedProjector K U c i hi pt s hs D
    {f : Cσ ≅ nativeActualModuleFixedSummand e // f.hom ≫ nativeActualModuleFixedInclusion e = j} :=
  nativeActualModuleFixedSummandFromSplit
    (nativeD5OriginalKappaSameULocalMarkedUnit K U c i hi pt s hs D)
    (nativeD5OriginalKappaSameULocalMarkedProjection K U c i hi pt s hs D)
    (nativeD5OriginalKappaSameULocalMarked_split K U c i hi pt s hs D)
    (nativeD5OriginalKappaSameULocalMarkedProjector K U c i hi pt s hs D) rfl

#print axioms nativeD5OriginalKappaSameULocalMarkedUnit
#print axioms nativeD5OriginalKappaSameULocalMarkedProjection
#print axioms nativeD5OriginalKappaSameULocalMarked_split
#print axioms nativeD5OriginalKappaSameULocalMarkedFixedIso
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
