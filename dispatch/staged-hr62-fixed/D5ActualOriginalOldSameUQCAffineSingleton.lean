import D5ActualOriginalChosenMeetRetractsStacksInput
import D5ActualOriginalCechStacksOrderedWindow

/-! Exact affine-QC applicability for the singleton windows used to
lift sections of the literal quotient. The input is the actual local
finite structure retracts of the same old U, not positive vanishing. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas

universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalOldSameUEnd_affineSingletonQCData
    (U : (independentOldRawScheme K).Modules)
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (V : (independentOldRawScheme K).Opens) (_ : x ∈ V) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U V (Fin n))) :
    nativeActualAffineQC (literalSixChartScheme K)
        (nativeActualMeetEndModuleSheaf (nativeD5OriginalChosenBundleOnLiteralSix K U)) ∧
      ∀ s : Intersection 6 0,
        Nonempty (NativeActualSpecOpenPresentation (nativeD5OriginalCechWindow K ⊤ s.val)) := by
  refine ⟨nativeD5OriginalChosenEndAffineQC_of_oldMeetRetracts K U localRetracts, ?_⟩
  intro s
  let t := nativeCechStacksOrderedIndex 6 0 s
  have h : nativeD5OriginalCechTupleOpen K t = nativeD5OriginalCechWindow K ⊤ s.val :=
    nativeD5OriginalCechTupleOpen_orderedWindow K s
  exact (congrArg (fun W : (literalSixChartScheme K).Opens =>
    Nonempty (NativeActualSpecOpenPresentation W)) h).mp ⟨nativeD5OriginalCechTupleSpecPresentation K t⟩

#print axioms nativeD5OriginalOldSameUEnd_affineSingletonQCData
end HigherReconstruction.D5ActualAffine
end
