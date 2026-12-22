import HigherReconstruction.DiagonalBRTVLiteralSuspendPart31

/-! The other actual differential of the same signed suspension.
The fixed parity transport is coordinate-identical. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor

universe u
variable {A : Type u} [CommRing A] {f : A} (Q : Factor A f)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalSuspendDZero21 (x : (literalSuspendFactor31 Q).size.part A 0) :
    literalSuspendPart31 Q (-1) 0 (by decide) ((literalSuspendFactor31 Q).d₀ x) =
      -(Q.d₁ (literalSuspendPart31 Q 0 (-1) (by decide) x)) := by
  apply Subtype.ext
  funext i
  change ∑ j, (-Q.D i j)*x.val j = -(∑ j, Q.D i j*x.val j)
  simp only [neg_mul,Finset.sum_neg_distrib]

#print axioms literalSuspendDZero21
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
