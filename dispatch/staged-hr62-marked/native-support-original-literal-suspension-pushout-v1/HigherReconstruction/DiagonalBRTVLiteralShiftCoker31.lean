import HigherReconstruction.DiagonalBRTVMatrixReal

/-! The actual middle free-reduction object of the literal
matrix-factorization suspension, using the original two parity
arrows, not a separately chosen Coker representative. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
universe u
variable {A : Type u} [CommRing A] {f : A} (Q : Factor A f)

def literalShiftScalar31 : Q.size.part A (-1) →ₗ[A] Q.size.part A (-1) :=
  f • LinearMap.id

abbrev literalShiftFree31 := Q.size.part A (-1) ⧸ LinearMap.range (literalShiftScalar31 Q)
abbrev literalShiftCok31 := Q.size.part A (-1) ⧸ LinearMap.range Q.d₀

def literalShiftIncl31 : Q.cok →ₗ[A] literalShiftFree31 Q :=
  (LinearMap.range Q.d₁).mapQ (LinearMap.range (literalShiftScalar31 Q)) Q.d₀ (by
    rintro a ⟨u,rfl⟩
    exact ⟨u,(Q.odd_sq u).symm⟩)

def literalShiftProj31 : literalShiftFree31 Q →ₗ[A] literalShiftCok31 Q :=
  (LinearMap.range (literalShiftScalar31 Q)).mapQ (LinearMap.range Q.d₀) LinearMap.id (by
    rintro a ⟨u,rfl⟩
    exact ⟨Q.d₁ u,Q.odd_sq u⟩)

theorem literalShiftIncl_mk31 (a : Q.size.part A 0) :
    literalShiftIncl31 Q ((LinearMap.range Q.d₁).mkQ a) =
      (LinearMap.range (literalShiftScalar31 Q)).mkQ (Q.d₀ a) := rfl

theorem literalShiftProj_mk31 (u : Q.size.part A (-1)) :
    literalShiftProj31 Q ((LinearMap.range (literalShiftScalar31 Q)).mkQ u) =
      (LinearMap.range Q.d₀).mkQ u := rfl

theorem literalShiftFree_killed31 (u : literalShiftFree31 Q) : f • u=0 := by
  obtain ⟨v,rfl⟩ := (LinearMap.range (literalShiftScalar31 Q)).mkQ_surjective u
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v,rfl⟩

theorem literalShiftCok_killed31 (u : literalShiftCok31 Q) : f • u=0 := by
  obtain ⟨v,rfl⟩ := (LinearMap.range Q.d₀).mkQ_surjective u
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨Q.d₁ v,Q.odd_sq v⟩

#print axioms literalShiftIncl31
#print axioms literalShiftProj31
#print axioms literalShiftIncl_mk31
#print axioms literalShiftProj_mk31
#print axioms literalShiftFree_killed31
#print axioms literalShiftCok_killed31
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
