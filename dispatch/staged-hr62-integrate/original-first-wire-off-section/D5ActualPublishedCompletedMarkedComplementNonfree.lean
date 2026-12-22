import D5ActualPublishedCompletedSameTimeBasicFrame
import D5ActualPublishedCompletedMarkedEndEquiv
import D5ActualFiniteGlobalSectionsFromAugmentation

/-! On the actual chosen free split, a basic marked central frame
precludes freeness of the literal completed Γ(p) complement.
Finiteness and the named actual pushforward comparison remain the
specific hypotheses on the same completed scheme and sheaf. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {T' : (publishedCompletedCentralSurface K c i hi).Modules}
variable (j : nativeStructureModule (publishedIndependentCompleted K c i hi) ⟶ T)
  (p : T ⟶ nativeStructureModule (publishedIndependentCompleted K c i hi))
  (split : j ≫ p = 𝟙 _)

local notation "R₀" => Local.BaseRing c
local notation "a₀" => nativeD5PublishedCompletedGammaForTimeCut K c i hi
local notation "M₀" => NativeD5PublishedCompletedMarkedComplement K c i hi j p split

theorem nativeD5PublishedCompletedMarkedComplement_nonfree
    (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T T')
    (finite : NativeD5PublishedActualCompletedEndFinite K c i hi T)
    (hp : NativeD5PublishedCompletedActualEndPushBijective K c i hi T)
    (v : Option (Fin 5) → End T) (idem : ∀ a, v a * v a = v a)
    (basic : NativeD5PublishedActualCentralBasicFrame K c i hi cut v) :
    letI : Module R₀ M₀ := nativeD5PublishedCompletedComplementModule K c i hi j p split
    ¬ Module.Free R₀ M₀ := by
  letI : IsLocalRing R₀ := local_ring c
  letI : Module R₀ (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a₀ T
  letI : Algebra R₀ (End T) := nativeActualGlobalEndBaseAlgebra a₀ T
  letI : Module R₀ M₀ := nativeD5PublishedCompletedComplementModule K c i hi j p split
  letI : Module.Finite R₀ (NativeActualGlobalSections T) :=
    nativeActualGlobalSections_finite_of_original_split a₀ j p split finite
  let F := nativeD5PublishedCompletedMarkedSectionSplit K c i hi j p split
  let φ : End T ≃+* Module.End R₀ (R₀ × M₀) :=
    (nativeD5PublishedCompletedMarkedEndEquiv K c i hi j p split hp).toRingEquiv
  letI : Module.Finite R₀ (R₀ × M₀) :=
    Module.Finite.of_surjective F.coordinates.toLinearMap F.coordinates.surjective
  have mark : Restriction.McKay v :=
    nativeD5PublishedCompleted_mckay_of_sameCentralBasic K c i hi cut finite v idem basic
  intro hf
  letI : Module.Free R₀ M₀ := hf
  exact Restriction.nonfree φ mark (inferInstance : Module.Free R₀ (R₀ × M₀))

#print axioms nativeD5PublishedCompletedMarkedComplement_nonfree
end HigherReconstruction.D5ActualAffine
end
