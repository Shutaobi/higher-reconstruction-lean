import HigherReconstruction.HRMarkedCFAffineRawVelocity31

/-! Read the genuine original propagator for arbitrary raw tangent
directions before selecting the printed first-i affine gauge. Both
point and velocity are restored along the same positive-affine arrow. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {b m : ℕ}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

def cfOriginalRawPoint31 (U : CFConfPlus31 K b m) : Vertex b m → K × K
  | .inl i => U.air i
  | .inr j => (U.real j,0)

def cfOriginalRawTangent31 (v : CFOriginalRawVelocity31 K b m) : Vertex b m → K × K
  | .inl i => v.air i
  | .inr j => (v.ground j,0)

theorem cfOriginalRawPosition_air31 (U : CFConfPlus31 K b m) (i : Fin (b+1)) :
    cfAffinePoint31 (U.air 0).1 (U.air 0).2 (aerial (cfNormalizeAffineRaw31 U) i) = U.air i := by
  cases i using Fin.cases with
  | zero =>
    apply Prod.ext
    · simp [cfAffinePoint31,aerial]
    · simp [cfAffinePoint31,aerial]
  | succ i =>
    exact cfAffine_restore_normalized31 (U.air 0).1 (U.air 0).2 (ne_of_gt (U.positive 0)) (U.air i.succ)

theorem cfOriginalRawPosition_vertex31 (U : CFConfPlus31 K b m) (j : Vertex b m) :
    cfAffinePoint31 (U.air 0).1 (U.air 0).2 (point (cfNormalizeAffineRaw31 U) j) = cfOriginalRawPoint31 U j := by
  cases j with
  | inl i => exact cfOriginalRawPosition_air31 U i
  | inr j =>
    change cfAffinePoint31 (U.air 0).1 (U.air 0).2
      (((U.real j-(U.air 0).1)/(U.air 0).2),0) = (U.real j,0)
    have e := cfAffine_restore_normalized31 (U.air 0).1 (U.air 0).2 (ne_of_gt (U.positive 0)) (U.real j,0)
    simpa only [cfAffinePointNormalize31,zero_div] using e

theorem cfOriginalRawVelocity_vertex31 (U : CFConfPlus31 K b m) (v : CFOriginalRawVelocity31 K b m)
    (j : Vertex b m) :
    cfAffineVelocity31 (v.air 0).1 (v.air 0).2 (U.air 0).2
      (point (cfNormalizeAffineRaw31 U) j) (tangent (cfNormalizeRawVelocity31 U v) j) =
      cfOriginalRawTangent31 v j := by
  cases j with
  | inl i => exact cfOriginalRawVelocity_air31 U v i
  | inr j => exact cfOriginalRawVelocity_ground31 U v j

theorem cfOriginalRawAngularForm_readsGauge31 (U : CFConfPlus31 K b m) (v : CFOriginalRawVelocity31 K b m)
    (i : Fin (b+1)) (j : Vertex b m) :
    dArg (cfOriginalRawPoint31 U j-U.air i) (cfOriginalRawTangent31 v j-v.air i) -
      dArg (cfOriginalRawPoint31 U j-bar (U.air i)) (cfOriginalRawTangent31 v j-bar (v.air i)) =
      form (cfNormalizeAffineRaw31 U) (cfNormalizeRawVelocity31 U v) i j := by
  have p := cfGaugeAmbientEdge_restrict31 (U.air 0).1 (U.air 0).2 (v.air 0).1 (v.air 0).2
    (ne_of_gt (U.positive 0)) (cfNormalizeAffineRaw31 U) (cfNormalizeRawVelocity31 U v) i j
  simpa only [cfGaugeAmbientEdge31,cfOriginalRawPosition_air31,cfOriginalRawPosition_vertex31,
    cfOriginalRawVelocity_air31,cfOriginalRawVelocity_vertex31] using p

#print axioms cfOriginalRawPosition_vertex31
#print axioms cfOriginalRawVelocity_vertex31
#print axioms cfOriginalRawAngularForm_readsGauge31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
