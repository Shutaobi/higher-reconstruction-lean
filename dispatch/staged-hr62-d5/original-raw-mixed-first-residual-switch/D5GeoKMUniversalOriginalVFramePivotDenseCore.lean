import D5GeoKMUniversalOriginalVFrameActualPivotOverlap

/-! Checking original v ambient polynomials in the common dense ring
is independent of the raw first-wire normalization. Keep the principal
read and the old dense read explicitly typed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual

open W4Universal OriginalRatioAmbient
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev originalVFramePivotLocalizedAmbient (f : Fin 4 → Bool) (r : Fin 5) (a : ResidualAmbient K) :
    AmbientOverlap K (actualOriginalVChangingSlots f r) :=
  ambientProjectiveSwitch K (actualOriginalVChangingSlots f r)
    (ambientOpen K (actualOriginalVChangingSlots f r) a)

theorem originalVFramePivotLocalizedAmbient_oldDense (f : Fin 4 → Bool) (r : Fin 5)
    (a : ResidualAmbient K) :
    localizedResidualSigma K r (actualOriginalVChangingSlots f r)
      (localizedAmbientPivotRead K r (actualOriginalVChangingSlots f r) (originalVFramePivotLocalizedAmbient K f r a)) =
      actualOriginalVFrameRead K f a := by
  let J := actualOriginalVChangingSlots f r
  let b : AmbientOverlap K J := originalVFramePivotLocalizedAmbient K f r a
  let gamma : AmbientOverlap K J →+* OldVDense K := localizedGraphGamma K r J
  let sigma : SwitchedPivot K r J →+* OldVDense K := localizedResidualSigma K r J
  let ambientRead : AmbientOverlap K J →+* SwitchedPivot K r J := localizedAmbientPivotRead K r J
  have h : gamma b = sigma (ambientRead b) := DFunLike.congr_fun (localizedGraphGamma_factor_pivot K r J) b
  have g : gamma b = actualOriginalVFrameRead K f a :=
    DFunLike.congr_fun (actualOriginalVFrame_graph_overlap_read K f r) a
  exact h.symm.trans g

#print axioms originalVFramePivotLocalizedAmbient_oldDense

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
