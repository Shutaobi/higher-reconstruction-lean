import HigherReconstruction.HRMarkedCFAmbientAerialOrientation31
import HigherReconstruction.HRMarkedCFAffineRawOriginalRow31

/-! The other first-i chart, chosen by an actual aerial relabel,
reads exactly the original CF propagator on the same parent edge.
Both original and reflected form terms are linked by the previously
checked raw angle theorem; vertex transport is just the genuine label. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {b m : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 145000

def cfCFAerialRelabelVertex31 (σ : Equiv.Perm (Fin (b+1))) : Equiv.Perm (Vertex b m) :=
  Equiv.sumCongr σ (Equiv.refl (Fin m))

omit [Field K] [LinearOrder K] in
def cfCFAerialRelabelVelocity31 (σ : Equiv.Perm (Fin (b+1))) (v : CFOriginalRawVelocity31 K b m) :
    CFOriginalRawVelocity31 K b m where
  air i := v.air (σ i)
  ground := v.ground

theorem cfCFAerialRelabelPrintedForm31
    (σ : Equiv.Perm (Fin (b+1))) (U : CFConfPlus31 K b m) (v : CFOriginalRawVelocity31 K b m)
    (i : Fin (b+1)) (j : Vertex b m) :
    form (cfNormalizeAffineRaw31 (cfCFAerialRelabel31 σ U))
      (cfNormalizeRawVelocity31 (cfCFAerialRelabel31 σ U) (cfCFAerialRelabelVelocity31 σ v)) i j =
    form (cfNormalizeAffineRaw31 U) (cfNormalizeRawVelocity31 U v) (σ i) (cfCFAerialRelabelVertex31 σ j) := by
  rw [← cfOriginalRawAngularForm_readsGauge31 (cfCFAerialRelabel31 σ U) (cfCFAerialRelabelVelocity31 σ v) i j,
    ← cfOriginalRawAngularForm_readsGauge31 U v (σ i) (cfCFAerialRelabelVertex31 σ j)]
  cases j <;> rfl

#print axioms cfCFAerialRelabelPrintedForm31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
