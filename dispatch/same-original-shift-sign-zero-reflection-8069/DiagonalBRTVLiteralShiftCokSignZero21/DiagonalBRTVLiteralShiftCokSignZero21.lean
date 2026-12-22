import HigherReconstruction.DiagonalBRTVLiteralShiftCokSign31

/-! Zero reflection for the very same original sign-removal map.
No new quotient or changed matrix is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor

universe u
variable {A : Type u} [CommRing A] {f : A} (Q : Factor A f)

theorem literalShiftCokRemoveSign_eqZero21
    (z : Q.size.part A (-1) ⧸ LinearMap.range (-Q.d₀)) :
    literalShiftCokRemoveSign31 Q z = 0 ↔ z = 0 := by
  obtain ⟨x,rfl⟩ := (LinearMap.range (-Q.d₀)).mkQ_surjective z
  rw [literalShiftCokRemoveSign_mk31]
  change (Submodule.Quotient.mk x : Q.size.part A (-1) ⧸ LinearMap.range Q.d₀) = 0 ↔
    (Submodule.Quotient.mk x : Q.size.part A (-1) ⧸ LinearMap.range (-Q.d₀)) = 0
  simp only [Submodule.Quotient.mk_eq_zero, literalShiftCok_rangeNeg31]

#print axioms literalShiftCokRemoveSign_eqZero21
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
