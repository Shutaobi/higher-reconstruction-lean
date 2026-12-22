import HigherReconstruction.HRMarkedCFAerialSwapExactPairNormalize31
import HigherReconstruction.HRMarkedCFRealDirectionalColumns31

/-! Normalize the true point/tangent on the same Factor (not a new
graph chosen to fit). On a graph with actual nonfirst pivot this
recovers exactly the original normalized printed chart and jet. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {a b m : ℕ}
set_option maxHeartbeats 1450000

def cfRealFactorSwapVertex31 (ha : 0<a) (i : Fin a) : (Fin a ⊕ Fin m) → (Fin a ⊕ Fin m)
  | .inl j => .inl (Equiv.swap ⟨0,ha⟩ i j)
  | .inr j => .inr j

def cfRealFactorAerialNormalizedAt31 (B : Factor a m) (x : B.X (K:=K)) (j : Option B.Axis)
    (ha : 0<a) (i : Fin a) (v : Fin a ⊕ Fin m) : CFRealPointDirection31 K :=
  let Q := cfRealFactorDirectionalPair31 B x j
  let p := Q (.inl i)
  cfRealAffineNormalizePair31 p.1.1 p.1.2 p.2.1 p.2.2 (Q (cfRealFactorSwapVertex31 ha i v))

def cfRealGraphChartDirection31 (j : Option (Slot b m)) : Chart K b m :=
  match j with
  | none => 0
  | some j => Pi.single j 1

theorem cfRealFactorGraphDirectionalPair31 (G : Graph b m) (x : OpenChart K b m)
    (j : Option (Slot b m)) (v : Vertex b m) :
    cfRealFactorDirectionalPair31 (.graph G) x j v =
      (point x.val v,tangent (cfRealGraphChartDirection31 (K:=K) j) v) := by
  cases j with
  | some j => rfl
  | none =>
    change (point x.val v,(0:K × K)) = (point x.val v,tangent (0:Chart K b m) v)
    apply Prod.ext
    · rfl
    · cases v with
      | inl i => cases i using Fin.cases <;> rfl
      | inr i => rfl

theorem cfRealFactorAerialNormalizedAt_graphSucc31 (G : Graph b m) (x : OpenChart K b m)
    (j : Option (Slot b m)) (i : Fin b) (v : Vertex b m) :
    cfRealFactorAerialNormalizedAt31 (.graph G) x j (Nat.succ_pos b) i.succ v =
      (point (cfNormalizeAffineRaw31 (cfCFAerialSwapConfig31 i x)) v,
        tangent (cfNormalizeRawVelocity31 (cfCFAerialSwapConfig31 i x)
          (cfCFAerialSwapVelocity31 i (cfRealGraphChartDirection31 j))) v) := by
  unfold cfRealFactorAerialNormalizedAt31
  simp only [cfRealFactorGraphDirectionalPair31]
  have hv : cfRealFactorSwapVertex31 (m:=m) (Nat.succ_pos b) i.succ v = cfCFAerialSwapVertex31 i v := by
    cases v <;> rfl
  have hp : point x.val (.inl i.succ) = (x.val (.inl (i,false)),x.val (.inl (i,true))) := rfl
  have ht : tangent (cfRealGraphChartDirection31 (K:=K) j) (.inl i.succ) =
      (cfRealGraphChartDirection31 j (.inl (i,false)),cfRealGraphChartDirection31 j (.inl (i,true))) := rfl
  rw [hp,ht,hv]
  exact cfCFAerialSwapGaugePair_read31 i x (cfRealGraphChartDirection31 j) v

#print axioms cfRealFactorGraphDirectionalPair31
#print axioms cfRealFactorAerialNormalizedAt_graphSucc31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
