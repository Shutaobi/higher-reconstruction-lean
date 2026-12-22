import HigherReconstruction.HRMarkedCFPrintedWeight31

/-! On the same frozen chart and the same ordered top graph, putting
a full-turn denominator on each angle row agrees pointwise with the
volume factor used by the actual weight. No claim about a generic
integrator, chart replacement, or Stokes is used here. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
universe z
variable {K : Type z} [Field K] [LinearOrder K] {b m : ℕ}

def printedCFPerEdgeNormalizedDensity31 (τ : K) (G : Graph b m) (x : OpenChart K b m) : K :=
  (Matrix.of (fun e j =>
    printedCFAngleForm31 x.val (Pi.single j 1) (G.src e) (G.dst e) / τ)).det

theorem printedCFPerEdgeNormalizedDensity_eq31 (τ : K) (G : Graph b m) (x : OpenChart K b m) :
    printedCFPerEdgeNormalizedDensity31 τ G x =
      printedCFDensity31 G x / τ ^ Fintype.card (Slot b m) := by
  let B : Matrix (Slot b m) (Slot b m) K := Matrix.of fun e j =>
    printedCFAngleForm31 x.val (Pi.single j 1) (G.src e) (G.dst e)
  have h : (Matrix.of (fun e j =>
      printedCFAngleForm31 x.val (Pi.single j 1) (G.src e) (G.dst e) / τ) :
      Matrix (Slot b m) (Slot b m) K) = τ⁻¹ • B := by
    ext e j
    change printedCFAngleForm31 x.val (Pi.single j 1) (G.src e) (G.dst e) / τ =
      τ⁻¹ * printedCFAngleForm31 x.val (Pi.single j 1) (G.src e) (G.dst e)
    exact (div_eq_mul_inv _ _).trans (mul_comm _ _)
  calc
    _ = (τ⁻¹ • B).det := congrArg Matrix.det h
    _ = (τ⁻¹) ^ Fintype.card (Slot b m) * B.det := Matrix.det_smul B τ⁻¹
    _ = _ := by
      change (τ⁻¹) ^ Fintype.card (Slot b m) * printedCFDensity31 G x = _
      rw [inv_pow,div_eq_mul_inv]
      exact mul_comm _ _

#print axioms printedCFPerEdgeNormalizedDensity_eq31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
