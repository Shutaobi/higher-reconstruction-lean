import HigherReconstruction.HRMarkedCFAerialGaugeSwapPrimitive31
import HigherReconstruction.HRMarkedCFRealAffinePairNormalize31

/-! Exact relation between the actual printed graph's reanchored
chart and the point/tangent readings in its raw original labels,
with the identical swapped original aerial and the original ground
labels untouched. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open Star.ParametricFace.RealFace
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {b m : ℕ}
set_option maxHeartbeats 1450000

def cfCFAerialSwapVertex31 (i : Fin b) : Vertex b m → Vertex b m
  | .inl j => .inl (Equiv.swap 0 i.succ j)
  | .inr j => .inr j

theorem cfCFAerialSwapRawPair_vertex31 (i : Fin b) (x : OpenChart K b m)
    (w : Chart K b m) (v : Vertex b m) :
    (cfOriginalRawPoint31 (cfCFAerialSwapConfig31 i x) v,
      cfOriginalRawTangent31 (cfCFAerialSwapVelocity31 i w) v) =
        (point x.val (cfCFAerialSwapVertex31 i v),tangent w (cfCFAerialSwapVertex31 i v)) := by
  cases v <;> rfl

theorem cfCFAerialSwapGaugePair_read31 (i : Fin b) (x : OpenChart K b m)
    (w : Chart K b m) (v : Vertex b m) :
    cfRealAffineNormalizePair31 (x.val (.inl (i,false))) (x.val (.inl (i,true)))
      (w (.inl (i,false))) (w (.inl (i,true)))
      (point x.val (cfCFAerialSwapVertex31 i v),tangent w (cfCFAerialSwapVertex31 i v)) =
        (point (cfNormalizeAffineRaw31 (cfCFAerialSwapConfig31 i x)) v,
          tangent (cfNormalizeRawVelocity31 (cfCFAerialSwapConfig31 i x) (cfCFAerialSwapVelocity31 i w)) v) := by
  let U := cfCFAerialSwapConfig31 i x
  let W := cfCFAerialSwapVelocity31 i w
  let P : CFRealPointDirection31 K :=
    (point (cfNormalizeAffineRaw31 U) v,tangent (cfNormalizeRawVelocity31 U W) v)
  have hx : U.air 0 = (x.val (.inl (i,false)),x.val (.inl (i,true))) := cfCFAerialSwapConfig_zero31 i x
  have hw : W.air 0 = (w (.inl (i,false)),w (.inl (i,true))) := cfCFAerialSwapVelocity_zero31 i w
  have e : cfRealApplyAffinePair31 (U.air 0).1 (U.air 0).2 (W.air 0).1 (W.air 0).2 P =
      (cfOriginalRawPoint31 U v,cfOriginalRawTangent31 W v) :=
    Prod.ext (cfOriginalRawPosition_vertex31 U v) (cfOriginalRawVelocity_vertex31 U W v)
  rw [hx,hw,cfCFAerialSwapRawPair_vertex31 i x w v] at e
  change cfRealAffineNormalizePair31 (x.val (.inl (i,false))) (x.val (.inl (i,true)))
    (w (.inl (i,false))) (w (.inl (i,true)))
    (point x.val (cfCFAerialSwapVertex31 i v),tangent w (cfCFAerialSwapVertex31 i v)) = P
  rw [← e]
  exact cfRealAffinePair_normalize_restore31 _ _ _ _ (ne_of_gt (x.property.1 i.succ)) P

#print axioms cfCFAerialSwapRawPair_vertex31
#print axioms cfCFAerialSwapGaugePair_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
