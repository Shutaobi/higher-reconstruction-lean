import D5ActualOriginalOldSameUStructureTransport

/-! The original old O inclusion and projection, transported to
the actual native chosen bundle using the canonical structure
module comparison. Its projector is the actual chosen End image. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {U : (independentOldRawScheme K).Modules}

local notation "Oold" => nativeStructureModule (independentOldRawScheme K)
local notation "Onative" => nativeStructureModule (literalSixChartScheme K)
local notation "T₀" =>
  NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U

def nativeD5OriginalOldSameUTransportedUnit (j : Oold ⟶ U) : Onative ⟶ T₀ :=
  (nativeD5OriginalOldSameUStructureTransport K).inv ≫
    (nativeD5OriginalOldSameUBundleEquivalence K).functor.map j

def nativeD5OriginalOldSameUTransportedProjection (p : U ⟶ Oold) : T₀ ⟶ Onative :=
  (nativeD5OriginalOldSameUBundleEquivalence K).functor.map p ≫
    (nativeD5OriginalOldSameUStructureTransport K).hom

theorem nativeD5OriginalOldSameUTransported_split
    (j : Oold ⟶ U) (p : U ⟶ Oold) (split : j ≫ p = 𝟙 Oold) :
    nativeD5OriginalOldSameUTransportedUnit K j ≫
      nativeD5OriginalOldSameUTransportedProjection K p = 𝟙 Onative := by
  let F := (nativeD5OriginalOldSameUBundleEquivalence K).functor
  let e := nativeD5OriginalOldSameUStructureTransport K
  change (e.inv ≫ F.map j) ≫ (F.map p ≫ e.hom) = 𝟙 Onative
  calc
    _ = e.inv ≫ (F.map j ≫ F.map p) ≫ e.hom := by simp only [Category.assoc]
    _ = e.inv ≫ F.map (j ≫ p) ≫ e.hom := by rw [F.map_comp]
    _ = _ := by rw [split, F.map_id, Category.id_comp, Iso.inv_hom_id]

theorem nativeD5OriginalOldSameUTransported_projector
    (j : Oold ⟶ U) (p : U ⟶ Oold) :
    nativeD5OriginalOldSameUTransportedProjection K p ≫
      nativeD5OriginalOldSameUTransportedUnit K j =
    (nativeD5IndependentOldActualGraphInput K).nativeChosenEndEquiv U (p ≫ j) := by
  let F := (nativeD5OriginalOldSameUBundleEquivalence K).functor
  let e := nativeD5OriginalOldSameUStructureTransport K
  calc
    _ = F.map (p ≫ j) := by
      change (F.map p ≫ e.hom) ≫ (e.inv ≫ F.map j) = F.map (p ≫ j)
      rw [F.map_comp]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := nativeD5OriginalOldSameUBundleEquivalence_end K U (p ≫ j)

#print axioms nativeD5OriginalOldSameUTransportedUnit
#print axioms nativeD5OriginalOldSameUTransportedProjection
#print axioms nativeD5OriginalOldSameUTransported_split
#print axioms nativeD5OriginalOldSameUTransported_projector
end HigherReconstruction.D5ActualAffine
end
