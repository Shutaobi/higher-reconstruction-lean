import HigherReconstruction.DiagonalBRTVLiteralSuspendPart31

/-! The actual d₁ of the literal suspension is the negative of
the original d₀, coordinate for coordinate. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
universe u
variable {A : Type u} [CommRing A] {f : A} (Q : Factor A f)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalSuspendDOne31 (x : (literalSuspendFactor31 Q).size.part A (-1)) :
    literalSuspendPart31 Q 0 (-1) (by decide) ((literalSuspendFactor31 Q).d₁ x) =
      -(Q.d₀ (literalSuspendPart31 Q (-1) 0 (by decide) x)) := by
  apply Subtype.ext
  funext i
  change ∑ j, (-Q.D i j)*x.val j = -(∑ j, Q.D i j*x.val j)
  simp only [neg_mul,Finset.sum_neg_distrib]

#print axioms literalSuspendDOne31
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
