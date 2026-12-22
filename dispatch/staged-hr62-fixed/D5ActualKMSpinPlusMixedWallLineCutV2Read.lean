import D5ActualKMSpinPlusMixedWallLineCut
import D5ActualKMSpinPlusMixedWallFromV2
import D5ActualKMSpinPlusWallV2AxisReadsOriginal
import D5ActualKMSpinPlusWallMixedV2PivotLeg

/-! The actual mixed cut restricts to the actual V₂ axis map, with
the exact original overlap projection and the same polynomial
coordinate. The terminal equality is on the entire wall plane. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusMixedWallLineCut_reads_V2_old (a : EAt K 2) :
    actualKMSpinPlusMixedWallLineCut K
      (actualKMSpinPlusMixedWallFromV2 K (actualKMSpinPlusWallV2AmbientRead K a)) =
      actualKMSpinPlusWallVLineToMixed K
        (actualKMSpinPlusWallV2PlaneAxis K (actualKMSpinPlusWallV2AmbientRead K a)) := by
  rw [actualKMSpinPlusMixedWallFromV2_reads_old,actualKMSpinPlusMixedWallLineCut_reads_old]
  have h := RingHom.congr_fun (actualKMSpinPlusWallMixedV2PivotRead_eq K) a
  have hu := RingHom.congr_fun (actualKMSpinPlusWallV2PlaneAxis_reads_original K) a
  exact h.trans (congrArg (actualKMSpinPlusWallVLineToMixed K) hu.symm)

theorem actualKMSpinPlusMixedWallLineCut_reads_V2 :
    (actualKMSpinPlusMixedWallLineCut K).comp (actualKMSpinPlusMixedWallFromV2 K) =
      (actualKMSpinPlusWallVLineToMixed K).comp (actualKMSpinPlusWallV2PlaneAxis K) := by
  let f := (actualKMSpinPlusMixedWallLineCut K).comp (actualKMSpinPlusMixedWallFromV2 K)
  let g := (actualKMSpinPlusWallVLineToMixed K).comp (actualKMSpinPlusWallV2PlaneAxis K)
  have read (x : EAt K 2) (y : ActualKMSpinPlusWallVPlane K)
      (h : actualKMSpinPlusWallV2AmbientRead K x = y) : f y = g y :=
    (congrArg f h.symm).trans ((actualKMSpinPlusMixedWallLineCut_reads_V2_old K x).trans (congrArg g h))
  apply MvPolynomial.ringHom_ext
  · intro a
    obtain ⟨b,rfl⟩ := (show Function.Surjective (actualKMSpinPlusWallRead K) from
      Ideal.Quotient.mk_surjective) a
    exact read (originalResidualBScalar K 2 b) _ (actualKMSpinPlusWallV2AmbientRead_C K b)
  · intro j
    cases j
    · exact read (pAt K 2) _ (actualKMSpinPlusWallV2AmbientRead_p K)
    · exact read (qAt K 2) _ (actualKMSpinPlusWallV2AmbientRead_q K)

#print axioms actualKMSpinPlusMixedWallLineCut_reads_V2_old
#print axioms actualKMSpinPlusMixedWallLineCut_reads_V2
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
