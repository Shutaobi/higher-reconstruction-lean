import HigherReconstruction.DiagonalBRTVLiteralShiftCoker31

/-! Removing the sign of the lower presentation matrix does not
change the cokernel projection. Both quotient reads retain the
same original odd representative, with no sign on that output. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
universe u
variable {A : Type u} [CommRing A] {f : A} (Q : Factor A f)
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 150000

theorem literalShiftCok_rangeNeg31 : LinearMap.range (-Q.d₀)=LinearMap.range Q.d₀ := by
  ext u
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨-x, (map_neg Q.d₀ x).trans hx⟩
  · rintro ⟨x,hx⟩
    refine ⟨-x,?_⟩
    rw [LinearMap.neg_apply,map_neg,neg_neg,hx]

def literalShiftCokRemoveSign31 :
    (Q.size.part A (-1) ⧸ LinearMap.range (-Q.d₀)) →ₗ[A] literalShiftCok31 Q :=
  (LinearMap.range (-Q.d₀)).mapQ (LinearMap.range Q.d₀) LinearMap.id (by
    intro u hu
    rw [literalShiftCok_rangeNeg31 Q] at hu
    exact hu)

theorem literalShiftCokRemoveSign_mk31 (x : Q.size.part A (-1)) :
    literalShiftCokRemoveSign31 Q ((LinearMap.range (-Q.d₀)).mkQ x) =
      (LinearMap.range Q.d₀).mkQ x := rfl

#print axioms literalShiftCok_rangeNeg31
#print axioms literalShiftCokRemoveSign_mk31
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
