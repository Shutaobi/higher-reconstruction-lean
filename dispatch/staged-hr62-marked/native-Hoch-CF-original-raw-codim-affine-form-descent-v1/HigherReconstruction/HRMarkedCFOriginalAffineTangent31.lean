import HigherReconstruction.HRMarkedCFAffinePropagator31

/-! Every tangent of the actual open raw CF space is a unique moving
anchor velocity plus a tangent of the very same first-aerial gauge.
The construction below reads both real and aerial tangent components;
in particular it does not require the affine velocity to vanish. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ}
set_option maxHeartbeats 1300000

abbrev CFOriginalRawTangent31 (K : Type z) (b m : ℕ) :=
  (Fin (b+1) → K × K) × (Fin m → K)

def cfOriginalRawTangentAt31 (v : CFOriginalRawTangent31 K b m) : Vertex b m → K × K
  | .inl i => v.1 i
  | .inr i => (v.2 i,0)

def cfOriginalAffineTangentBody31 (s : K) (x : Chart K b m) (v : CFOriginalRawTangent31 K b m) : Chart K b m
  | .inl (i,false) => ((v.1 i.succ).1 - ((v.1 0).1+(v.1 0).2*(aerial x i.succ).1))/s
  | .inl (i,true) => ((v.1 i.succ).2 - (v.1 0).2*(aerial x i.succ).2)/s
  | .inr i => (v.2 i - ((v.1 0).1+(v.1 0).2*x (.inr i)))/s

private theorem cfAffineTangentReadScalar31 (s a b : K) (hs : s ≠ 0) :
    a+s*((b-a)/s) = b := by
  rw [mul_comm s,div_mul_cancel₀ _ hs]
  ring

theorem cfOriginalAffineTangent_air31 (s : K) (hs : s ≠ 0)
    (x : Chart K b m) (v : CFOriginalRawTangent31 K b m) (i : Fin (b+1)) :
    cfAffineVelocity31 (v.1 0).1 (v.1 0).2 s (aerial x i) (speed (cfOriginalAffineTangentBody31 s x v) i) = v.1 i := by
  cases i using Fin.cases with
  | zero =>
    apply Prod.ext
    · change (v.1 0).1+(v.1 0).2*0+s*0 = (v.1 0).1
      rw [mul_zero,mul_zero,add_zero,add_zero]
    · change (v.1 0).2*1+s*0 = (v.1 0).2
      rw [mul_one,mul_zero,add_zero]
  | succ i =>
    apply Prod.ext
    · change ((v.1 0).1+(v.1 0).2*(aerial x i.succ).1) +
        s*(((v.1 i.succ).1-((v.1 0).1+(v.1 0).2*(aerial x i.succ).1))/s) = (v.1 i.succ).1
      exact cfAffineTangentReadScalar31 s _ _ hs
    · change (v.1 0).2*(aerial x i.succ).2+s*(((v.1 i.succ).2-(v.1 0).2*(aerial x i.succ).2)/s) =
        (v.1 i.succ).2
      exact cfAffineTangentReadScalar31 s _ _ hs

theorem cfOriginalAffineTangent_vertex31 (s : K) (hs : s ≠ 0)
    (x : Chart K b m) (v : CFOriginalRawTangent31 K b m) (j : Vertex b m) :
    cfAffineVelocity31 (v.1 0).1 (v.1 0).2 s (point x j) (tangent (cfOriginalAffineTangentBody31 s x v) j) =
      cfOriginalRawTangentAt31 v j := by
  cases j with
  | inl j => exact cfOriginalAffineTangent_air31 s hs x v j
  | inr j =>
    apply Prod.ext
    · change ((v.1 0).1+(v.1 0).2*x (.inr j)) + s*((v.2 j-((v.1 0).1+(v.1 0).2*x (.inr j)))/s) =
        v.2 j
      exact cfAffineTangentReadScalar31 s _ _ hs
    · change (v.1 0).2*0+s*0=0
      rw [mul_zero,mul_zero,add_zero]

#print axioms cfOriginalAffineTangent_air31
#print axioms cfOriginalAffineTangent_vertex31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
