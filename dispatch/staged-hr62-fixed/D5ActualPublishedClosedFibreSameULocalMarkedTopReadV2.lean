import D5ActualPublishedClosedFibreSameULocalMarkedSplit
import D5ActualPublishedClosedFibreWindowScalarColumnRowTop
import D5ActualPublishedClosedFibreSameULocalModuleSectionEquivRead

/-! Evaluate the two native marked fibre sheaf arrows on their
actual window. Their reads are exactly the original old maps
extended by rho and normalized by the literal structure tensor
unit, not new maps selected after the section equivalence. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GenericDoubleRoot Weyl Singular HROriginalKMIndependentOldRawAtlas
open HigherReconstruction.D5ActualAffine
open scoped TensorProduct BigOperators
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules) (c i : K) (hi : i ^ 2 = -1)
variable (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
variable (s : Finset (Fin 6)) (hs : s.Nonempty) (D : NativeActualOriginalKarMarkedChoice U)
local notation "Xκ" => publishedCompletedFieldFibre K c i hi (residue c)
local notation "Iσ" => (s.image nativeD5SixChartIndex)
local notation "Wσ" => publishedClosedFibreFiniteOpen K c i hi Iσ
local notation "Aσ" => NativeD5OriginalKappaOldWindowRing K Iσ
local notation "Bσ" => NativeD5OriginalKappaFibreWindowRing K c i hi Iσ
local notation "Mσ" => NativeD5OriginalKappaOldWindowUSections K U Iσ
local notation "Fσ" => nativeD5OriginalKappaSameUFiniteFace_chosenFreeSectionSplit K U c i hi pt s hs
local notation "Lσ" => nativeD5OriginalKappaSameULocalModule K U c i hi pt s hs
local notation "eσ" => nativeD5OriginalKappaSameULocalProjector K U c i hi pt s hs
local notation "Cσ" => nativeActualMeetCoefficientSheaf Wσ (nativeStructureModule Xκ)
local notation "aσ" => nativeD5OriginalKappaWindowStructureInsideEquiv K c i hi Iσ
local notation "vσ" => nativeD5OriginalKappaSameULocalMarkColumn K U c i hi pt s hs D
local notation "wσ" => nativeD5OriginalKappaSameULocalMarkRow K U c i hi pt s hs D
local notation "jσ" => nativeD5OriginalKappaSameULocalMarkedUnit K U c i hi pt s hs D
local notation "pσ" => nativeD5OriginalKappaSameULocalMarkedProjection K U c i hi pt s hs D
local notation "Θσ" => nativeD5OriginalKappaSameULocalModuleSectionEquiv K U c i hi pt s hs
local notation "eρ" => nativeD5OriginalKappaFibreWindowStructureTensorEquiv K c i hi Iσ
local notation "jρ" => nativeD5OriginalKappaOldUMarkedTensorUnit c i hi D Iσ
local notation "pρ" => nativeD5OriginalKappaOldUMarkedTensorProjection c i hi D Iσ

theorem nativeD5OriginalKappaSameULocalMarkedUnit_inclusion :
    jσ ≫ nativeActualModuleFixedInclusion eσ =
      nativeD5OriginalKappaWindowScalarColumn K c i hi Iσ (Fσ).n vσ := by
  let F := Fσ
  let e := eσ
  let he := nativeD5OriginalKappaSameULocalProjector_idempotent K U c i hi pt s hs
  let a := nativeActualModuleFixedInclusion e
  let b := nativeActualModuleFixedProjection e he
  let col := nativeD5OriginalKappaWindowScalarColumn K c i hi Iσ F.n
  have hcol : col vσ ≫ e = col vσ :=
    (nativeD5OriginalKappaWindowScalarColumn_comp_matrix K c i hi Iσ F.n vσ F.scalarMatrix).trans
      (congrArg col (funext (nativeD5OriginalKappaSameULocalMarkColumn_fixed K U c i hi pt s hs D)))
  have hba : b ≫ a = e := nativeActualModuleFixedProjection_projector e he
  change (col vσ ≫ b) ≫ a = col vσ
  rw [Category.assoc, hba, hcol]

theorem nativeD5OriginalKappaSameULocalMarkedUnit_top
    (x : chartSections Wσ Cσ) :
    letI : Algebra Aσ Bσ := nativeD5OriginalKappaWindowAlgebra K c i hi Iσ
    Θσ ((jσ).val.app (op Wσ) x) = jρ ((eρ).symm (aσ x)) := by
  let X := Xκ
  letI : Algebra Aσ Bσ := nativeD5OriginalKappaWindowAlgebra K c i hi Iσ
  let F := Fσ
  let P : X.Modules := nativeD5OriginalKappaWindowFreeSheaf K c i hi Iσ F.n
  let C : X.Modules := Cσ
  let y : chartSections Wσ Lσ := (jσ).val.app (op Wσ) x
  let z := nativeD5OriginalKappaWindowFreeRingCoordinates K c i hi Iσ F.n
  let a : Lσ ⟶ P := nativeActualModuleFixedInclusion eσ
  let col : C ⟶ P := nativeD5OriginalKappaWindowScalarColumn K c i hi Iσ F.n vσ
  let b : Bσ := aσ x
  have hain : a.val.app (op Wσ) y = col.val.app (op Wσ) x :=
    congrArg (fun f : C ⟶ P => f.val.app (op Wσ) x)
      (nativeD5OriginalKappaSameULocalMarkedUnit_inclusion K U c i hi pt s hs D)
  have hone : b • (eρ).symm 1 = (eρ).symm b :=
    ((eρ).symm.map_smul b (1 : Bσ)).symm.trans (congrArg (eρ).symm (mul_one b))
  calc
    _ = F.projection (z (a.val.app (op Wσ) y)) :=
      nativeD5OriginalKappaSameULocalModuleSectionEquiv_reads K U c i hi pt s hs y
    _ = F.projection (z (col.val.app (op Wσ) x)) :=
      congrArg (fun w : chartSections Wσ P => F.projection (z w)) hain
    _ = F.projection (b • vσ) :=
      congrArg F.projection (nativeD5OriginalKappaWindowScalarColumn_top K c i hi Iσ F.n vσ x)
    _ = b • F.projection vσ := F.projection.map_smul _ _
    _ = b • jρ ((eρ).symm 1) :=
      congrArg (fun w : Bσ ⊗[Aσ] Mσ => b • w)
        (DFunLike.congr_fun F.split (jρ ((eρ).symm 1)))
    _ = _ := ((jρ).map_smul b ((eρ).symm 1)).symm.trans (congrArg jρ hone)

theorem nativeD5OriginalKappaSameULocalMarkedProjection_top
    (x : chartSections Wσ Lσ) :
    letI : Algebra Aσ Bσ := nativeD5OriginalKappaWindowAlgebra K c i hi Iσ
    aσ ((pσ).val.app (op Wσ) x) = eρ (pρ (Θσ x)) := by
  let X := Xκ
  letI : Algebra Aσ Bσ := nativeD5OriginalKappaWindowAlgebra K c i hi Iσ
  let F := Fσ
  let P : X.Modules := nativeD5OriginalKappaWindowFreeSheaf K c i hi Iσ F.n
  let C : X.Modules := Cσ
  let a : Lσ ⟶ P := nativeActualModuleFixedInclusion eσ
  let row : P ⟶ C := nativeD5OriginalKappaWindowScalarRow K c i hi Iσ F.n wσ
  let y : chartSections Wσ P := a.val.app (op Wσ) x
  let z : Fin F.n → Bσ := nativeD5OriginalKappaWindowFreeRingCoordinates K c i hi Iσ F.n y
  let p : (Bσ ⊗[Aσ] Mσ) →ₗ[Bσ] Bσ := (eρ).toLinearMap.comp pρ
  let q : (Fin F.n → Bσ) →ₗ[Bσ] Bσ := p.comp F.projection
  let v := Pi.basisFun Bσ (Fin F.n)
  have hv (k : Fin F.n) : v k = Pi.single k 1 := Pi.basisFun_apply Bσ (Fin F.n) k
  have hz : (∑ k : Fin F.n, z k • v k) = z := by
    simpa only [v, Pi.basisFun_repr] using v.sum_repr z
  change aσ (row.val.app (op Wσ) y) = p (Θσ x)
  calc
    _ = ∑ k : Fin F.n, wσ k * z k :=
      nativeD5OriginalKappaWindowScalarRow_top K c i hi Iσ F.n wσ y
    _ = ∑ k : Fin F.n, z k • q (v k) := by
      apply Finset.sum_congr rfl
      intro k _
      change q (Pi.single k 1) * z k = z k * q (v k)
      rw [hv k]
      exact mul_comm _ _
    _ = q (∑ k : Fin F.n, z k • v k) := by rw [map_sum]; simp only [map_smul]
    _ = q z := congrArg (fun a : Fin F.n → Bσ => q a) hz
    _ = _ := congrArg p (nativeD5OriginalKappaSameULocalModuleSectionEquiv_reads K U c i hi pt s hs x).symm

#print axioms nativeD5OriginalKappaSameULocalMarkedUnit_inclusion
#print axioms nativeD5OriginalKappaSameULocalMarkedUnit_top
#print axioms nativeD5OriginalKappaSameULocalMarkedProjection_top
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
