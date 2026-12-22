import D5ActualCentralSummandRankSurvives
import HROriginalKMPublishedIndependentCompleted
import HigherReconstruction.D5GeoMarkedResidue
import HigherReconstruction.FVGerm

/-! Specialize rank survival to the independently realized original
completed contraction and the literal time-zero central cut. The
closed-map input is the actual map's named properness consequence. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedIndependentCompleted
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem actualPublishedCompletedCentralCut_rank_survives
    (proper_on_points : IsClosedMap (publishedIndependentCompletedContraction K c i hi).base)
    (rank : publishedIndependentCompleted K c i hi → ℕ)
    (zeroRank_open : IsOpen {x | rank x = 0})
    (positive_somewhere : ∃ x, rank x ≠ 0) :
    ∃ x : publishedIndependentCompleted K c i hi,
      Local.time c ∈ ((publishedIndependentCompletedContraction K c i hi).base x :
        PrimeSpectrum (Local.BaseRing c)).asIdeal ∧ rank x ≠ 0 := by
  letI : IsLocalRing (Local.BaseRing c) := Moment.Transfer.local_ring c
  let p : publishedIndependentCompleted K c i hi → PrimeSpectrum (Local.BaseRing c) :=
    (publishedIndependentCompletedContraction K c i hi).base
  exact actualCentralCut_has_nonzero_rank_of_nonzero_rank (R := Local.BaseRing c)
    p proper_on_points (Local.time c) (Moment.Transfer.GeometryMap.Reduction.Model.t_max c)
    rank zeroRank_open positive_somewhere

#print axioms actualPublishedCompletedCentralCut_rank_survives
end HigherReconstruction.D5ActualAffine
end
