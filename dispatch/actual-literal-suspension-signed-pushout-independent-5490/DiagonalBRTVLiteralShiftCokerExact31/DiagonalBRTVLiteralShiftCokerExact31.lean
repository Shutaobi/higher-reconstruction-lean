import HigherReconstruction.DiagonalBRTVLiteralShiftCoker31

/-! The actual original suspension short exact sequence, with
precisely the free reduction of the odd original parity module. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
universe u
variable {A : Type u} [CommRing A] {f : A} (Q : Factor A f)

theorem literalShiftIncl_inj31 (h₀ : Function.Injective Q.d₀) :
    Function.Injective (literalShiftIncl31 Q) := by
  have zeroDiff (z : Q.cok) (hz : literalShiftIncl31 Q z=0) : z=0 := by
    obtain ⟨a,rfl⟩ := (LinearMap.range Q.d₁).mkQ_surjective z
    change literalShiftIncl31 Q ((LinearMap.range Q.d₁).mkQ a)=0 at hz
    rw [literalShiftIncl_mk31] at hz
    obtain ⟨u,hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
    have h : Q.d₁ u=a := h₀ ((Q.odd_sq u).trans hu)
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨u,h⟩
  intro a b h
  apply sub_eq_zero.mp
  apply zeroDiff
  rw [map_sub,h,sub_self]

theorem literalShiftProj_surj31 : Function.Surjective (literalShiftProj31 Q) := by
  intro z
  obtain ⟨u,rfl⟩ := (LinearMap.range Q.d₀).mkQ_surjective z
  exact ⟨(LinearMap.range (literalShiftScalar31 Q)).mkQ u,rfl⟩

theorem literalShiftCoker_exact31 (b : literalShiftFree31 Q) :
    literalShiftProj31 Q b=0 ↔ ∃ a, literalShiftIncl31 Q a=b := by
  constructor
  · intro h
    obtain ⟨u,rfl⟩ := (LinearMap.range (literalShiftScalar31 Q)).mkQ_surjective b
    change literalShiftProj31 Q ((LinearMap.range (literalShiftScalar31 Q)).mkQ u)=0 at h
    rw [literalShiftProj_mk31] at h
    obtain ⟨a,ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    exact ⟨(LinearMap.range Q.d₁).mkQ a,
      (literalShiftIncl_mk31 Q a).trans (congrArg (LinearMap.range (literalShiftScalar31 Q)).mkQ ha)⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨a,rfl⟩ := (LinearMap.range Q.d₁).mkQ_surjective a
    change literalShiftProj31 Q (literalShiftIncl31 Q ((LinearMap.range Q.d₁).mkQ a))=0
    rw [literalShiftIncl_mk31,literalShiftProj_mk31]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a,rfl⟩

#print axioms literalShiftIncl_inj31
#print axioms literalShiftProj_surj31
#print axioms literalShiftCoker_exact31
end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
