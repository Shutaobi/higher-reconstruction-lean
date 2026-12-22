import HROriginalKMOldGenericBXActualPullback

/-! The honest double-principal window of the old independent
resolution is an affine open, by its already checked Cartesian
square with the literal Wire opens. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalOldWireBXLiftIndependent_isOpen :
    IsOpenImmersion (originalOldWireBXLiftIndependent K) := by
  letI : IsOpenImmersion (originalOldWireBXOpen K) := originalOldWireBXOpen_isOpen K
  rw [← (originalOldWireBX_independent_isPullback K).isoPullback_hom_fst]
  infer_instance

#print axioms originalOldWireBXLiftIndependent_isOpen
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
end
