import D5ActualPublishedCompletedMarkedSectionSplit

/-! The module to be used as the marked complement of the actual
completed section module. Its K and ambient S actions are restrictions
of the same R_c action, with no separately selected module. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable (j : nativeStructureModule (publishedIndependentCompleted K c i hi) ⟶ T)
  (p : T ⟶ nativeStructureModule (publishedIndependentCompleted K c i hi))
  (split : j ≫ p = 𝟙 _)

abbrev NativeD5PublishedCompletedMarkedComplement : Type u :=
  let a := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
  letI : Module (Local.BaseRing c) (NativeActualGlobalSections T) :=
    nativeActualGlobalSectionBaseModule a T
  ↥(LinearMap.ker (nativeD5PublishedCompletedMarkedSectionSplit K c i hi j p split).proj)

local notation "R₀" => Local.BaseRing c
local notation "S₀" => HigherReconstruction.D5Contact.Formal.S K
local notation "M₀" => NativeD5PublishedCompletedMarkedComplement K c i hi j p split

def nativeD5PublishedCompletedComplementModule : Module R₀ M₀ := by
  let a := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
  letI : Module R₀ (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
  change Module R₀ ↥(LinearMap.ker
    (nativeD5PublishedCompletedMarkedSectionSplit K c i hi j p split).proj)
  infer_instance

def nativeD5PublishedCompletedComplementGround : Module K M₀ := by
  letI : Module R₀ M₀ := nativeD5PublishedCompletedComplementModule K c i hi j p split
  exact Module.compHom M₀ (algebraMap K R₀)

def nativeD5PublishedCompletedComplementAmbient : Module S₀ M₀ := by
  letI : Module R₀ M₀ := nativeD5PublishedCompletedComplementModule K c i hi j p split
  exact Module.compHom M₀ (algebraMap S₀ R₀)

theorem nativeD5PublishedCompletedComplementGround_tower :
    letI : Module R₀ M₀ := nativeD5PublishedCompletedComplementModule K c i hi j p split
    letI : Module K M₀ := nativeD5PublishedCompletedComplementGround K c i hi j p split
    IsScalarTower K R₀ M₀ := by
  letI : Module R₀ M₀ := nativeD5PublishedCompletedComplementModule K c i hi j p split
  letI : Module K M₀ := nativeD5PublishedCompletedComplementGround K c i hi j p split
  change IsScalarTower K R₀ M₀
  exact IsScalarTower.of_algebraMap_smul (R := K) (A := R₀) (M := M₀)
    (fun (_ : K) (_ : M₀) => rfl)

theorem nativeD5PublishedCompletedComplementAmbient_tower :
    letI : Module R₀ M₀ := nativeD5PublishedCompletedComplementModule K c i hi j p split
    letI : Module S₀ M₀ := nativeD5PublishedCompletedComplementAmbient K c i hi j p split
    IsScalarTower S₀ R₀ M₀ := by
  letI : Module R₀ M₀ := nativeD5PublishedCompletedComplementModule K c i hi j p split
  letI : Module S₀ M₀ := nativeD5PublishedCompletedComplementAmbient K c i hi j p split
  change IsScalarTower S₀ R₀ M₀
  exact IsScalarTower.of_algebraMap_smul (R := S₀) (A := R₀) (M := M₀)
    (fun (_ : S₀) (_ : M₀) => rfl)

#print axioms NativeD5PublishedCompletedMarkedComplement
#print axioms nativeD5PublishedCompletedComplementModule
#print axioms nativeD5PublishedCompletedComplementGround_tower
#print axioms nativeD5PublishedCompletedComplementAmbient_tower
end HigherReconstruction.D5ActualAffine
end
