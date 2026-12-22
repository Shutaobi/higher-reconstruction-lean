import D5GeoKMUniversalOriginalVFrameCutCover

/-! The exact original universal v-side, before any Cartan
specialization. Any residue field point of any actual standard affine
dense kernel cut lies in one of the five original ordered pivot charts.
The coefficients are point evaluations of the universal old factors,
not required to be nonzero, and no model of the completed X_c is assumed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open W4Universal W4NativeSpecialization
universe u v
variable (K : Type u) [Field K] [CharZero K]

theorem actualOriginalVFrame_universal_pivot_cover {F : Type v} [Field F]
    (frame : Fin 4 → Bool) (point : ActualOriginalVFrameCut K frame →+* F) :
    ∃ r : Fin 5, OnResidualPivot
      (fun j => point (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame))
        (actualOriginalVFrameU K frame j)))
      (fun j => point (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame))
        (actualOriginalVFrameV K frame j))) r := by
  let q := Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame))
  let U := fun j => point (q (actualOriginalVFrameU K frame j))
  let V := fun j => point (q (actualOriginalVFrameV K frame j))
  let l := fun j => point (q (MvPolynomial.C (universalResidualFactor K j)))
  refine ordered_homogeneous_five_pivot_point_cover l U V ?_ ?_
  · intro j
    by_cases hj : frame j = true
    · left
      change point (q (actualOriginalVFrameU K frame j)) ≠ 0
      rw [actualOriginalVFrameU, if_pos hj, map_one, map_one]
      exact one_ne_zero
    · right
      change point (q (actualOriginalVFrameV K frame j)) ≠ 0
      rw [actualOriginalVFrameV, if_neg hj, map_one, map_one]
      exact one_ne_zero
  · intro j
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr (actualOriginalVFrame_incidence_in_kernel K frame j)
    have h := congrArg point hz
    simp only [map_sub, map_mul, map_zero] at h
    exact sub_eq_zero.mp h

#print axioms actualOriginalVFrame_universal_pivot_cover

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
