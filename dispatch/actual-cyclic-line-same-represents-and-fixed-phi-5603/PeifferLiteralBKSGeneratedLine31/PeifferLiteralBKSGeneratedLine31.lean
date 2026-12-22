import HigherReconstruction.FixedPhi

/-! Cyclic generation in the actual normalized algebraic Hochschild
quotient, with the sign proof before introducing a geometric chart. -/
noncomputable section
namespace HigherReconstruction.FixedPhi.Actions
variable {k C A M : Type*} [Field k] [CommRing C] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module C M] [SMulCommClass C k M]
  (a : Actions k C A M)

def literalGeneratedCycleLine31 (m : a.cycles) : Set a.HH3 :=
  FixedPhi.cyclic C (a.kappa m)

theorem literalGeneratedCycleLine_neg31 (m : a.cycles) :
    a.literalGeneratedCycleLine31 (-m) = a.literalGeneratedCycleLine31 m := by
  change FixedPhi.cyclic C (a.boundaries.mkQ (-m)) = FixedPhi.cyclic C (a.boundaries.mkQ m)
  rw [map_neg]
  ext y
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨-r, by rw [neg_smul, smul_neg]⟩
  · rintro ⟨r,rfl⟩
    exact ⟨-r, by rw [neg_smul, smul_neg, neg_neg]⟩

#print axioms literalGeneratedCycleLine_neg31
end HigherReconstruction.FixedPhi.Actions
end
