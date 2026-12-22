import HigherReconstruction.DiagonalBRTVLiteralShiftCoker31

/-! The complementary exact sequence on the other, original parity:
the same odd Coker enters the even parity reduced by the same equation,
and the output is the original Coker of d₁. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
universe u
variable {A : Type u} [CommRing A] {f : A} (Q : Factor A f)

def actualLiteralEvenScalar31 : Q.size.part A 0 →ₗ[A] Q.size.part A 0 :=
  f • LinearMap.id

abbrev actualLiteralEvenFree31 := Q.size.part A 0 ⧸ LinearMap.range (actualLiteralEvenScalar31 Q)

def actualLiteralEvenIncl31 : literalShiftCok31 Q →ₗ[A] actualLiteralEvenFree31 Q :=
  (LinearMap.range Q.d₀).mapQ (LinearMap.range (actualLiteralEvenScalar31 Q)) Q.d₁ (by
    rintro a ⟨u,rfl⟩
    exact ⟨u,(Q.even u).symm⟩)

def actualLiteralEvenProj31 : actualLiteralEvenFree31 Q →ₗ[A] Q.cok :=
  (LinearMap.range (actualLiteralEvenScalar31 Q)).mapQ (LinearMap.range Q.d₁) LinearMap.id (by
    rintro a ⟨u,rfl⟩
    exact ⟨Q.d₀ u,Q.even u⟩)

theorem actualLiteralEvenIncl_mk31 (u : Q.size.part A (-1)) :
    actualLiteralEvenIncl31 Q ((LinearMap.range Q.d₀).mkQ u) =
      (LinearMap.range (actualLiteralEvenScalar31 Q)).mkQ (Q.d₁ u) := rfl

theorem actualLiteralEvenProj_mk31 (u : Q.size.part A 0) :
    actualLiteralEvenProj31 Q ((LinearMap.range (actualLiteralEvenScalar31 Q)).mkQ u) =
      (LinearMap.range Q.d₁).mkQ u := rfl

theorem actualLiteralEvenFree_killed31 (u : actualLiteralEvenFree31 Q) : f • u = 0 := by
  obtain ⟨v,rfl⟩ := (LinearMap.range (actualLiteralEvenScalar31 Q)).mkQ_surjective u
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨v,rfl⟩

theorem actualLiteralEvenIncl_injective31 (h₁ : Function.Injective Q.d₁) :
    Function.Injective (actualLiteralEvenIncl31 Q) := by
  have zeroDiff (z : literalShiftCok31 Q) (hz : actualLiteralEvenIncl31 Q z = 0) : z = 0 := by
    obtain ⟨a,rfl⟩ := (LinearMap.range Q.d₀).mkQ_surjective z
    change actualLiteralEvenIncl31 Q ((LinearMap.range Q.d₀).mkQ a) = 0 at hz
    rw [actualLiteralEvenIncl_mk31] at hz
    obtain ⟨u,hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
    have h : Q.d₀ u = a := h₁ ((Q.even u).trans hu)
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨u,h⟩
  intro a b h
  apply sub_eq_zero.mp
  apply zeroDiff
  rw [map_sub,h,sub_self]

theorem actualLiteralEvenProj_surjective31 : Function.Surjective (actualLiteralEvenProj31 Q) := by
  intro z
  obtain ⟨u,rfl⟩ := (LinearMap.range Q.d₁).mkQ_surjective z
  exact ⟨(LinearMap.range (actualLiteralEvenScalar31 Q)).mkQ u,rfl⟩

theorem actualLiteralEvenCoker_exact31 (b : actualLiteralEvenFree31 Q) :
    actualLiteralEvenProj31 Q b = 0 ↔ ∃ a, actualLiteralEvenIncl31 Q a = b := by
  constructor
  · intro h
    obtain ⟨u,rfl⟩ := (LinearMap.range (actualLiteralEvenScalar31 Q)).mkQ_surjective b
    change actualLiteralEvenProj31 Q ((LinearMap.range (actualLiteralEvenScalar31 Q)).mkQ u) = 0 at h
    rw [actualLiteralEvenProj_mk31] at h
    obtain ⟨a,ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    exact ⟨(LinearMap.range Q.d₀).mkQ a,
      (actualLiteralEvenIncl_mk31 Q a).trans
        (congrArg (LinearMap.range (actualLiteralEvenScalar31 Q)).mkQ ha)⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨a,rfl⟩ := (LinearMap.range Q.d₀).mkQ_surjective a
    rw [actualLiteralEvenIncl_mk31,actualLiteralEvenProj_mk31]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a,rfl⟩

#print axioms actualLiteralEvenIncl_mk31
#print axioms actualLiteralEvenProj_mk31
#print axioms actualLiteralEvenFree_killed31
#print axioms actualLiteralEvenIncl_injective31
#print axioms actualLiteralEvenProj_surjective31
#print axioms actualLiteralEvenCoker_exact31

end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
