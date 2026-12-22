import HigherReconstruction.HHAngularCFIndex

namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration

/-- The finite coordinate reindexing is pinned by the published slice
order, not a choice of an arbitrary equivalence of finite sets. -/
def cf31OrderedSlotIndex (b n : ℕ) (s : Slot b n) : Fin (2*b+n) :=
  ⟨position s, by
    rcases s with ⟨j, _ | _⟩ | j
    · have h := j.isLt
      simp only [position]
      omega
    · have h := j.isLt
      simp only [position]
      omega
    · have h := j.isLt
      simp only [position]
      omega⟩

private theorem cf31OrderedSlotIndex_bijective (b n : ℕ) :
    Function.Bijective (cf31OrderedSlotIndex b n) := by
  have inj : Function.Injective (cf31OrderedSlotIndex b n) := by
    intro s t e
    apply position_injective
    exact congrArg Fin.val e
  refine ⟨inj,?_⟩
  have hc : Fintype.card (Fin (2*b+n)) ≤ Fintype.card (Slot b n) := by
    rw [Fintype.card_fin, dimension]
    omega
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, le_antisymm
    (Fintype.card_le_of_injective _ inj) hc⟩ |>.2

noncomputable def cf31OrderedSlotEquiv (b n : ℕ) : Slot b n ≃ Fin (2*b+n) :=
  Equiv.ofBijective (cf31OrderedSlotIndex b n) (cf31OrderedSlotIndex_bijective b n)

theorem cf31OrderedSlotEquiv_position (b n : ℕ) (s : Slot b n) :
    (cf31OrderedSlotEquiv b n s).val = position s := rfl

theorem cf31OrderedSlotEquiv_order (b n : ℕ) (s t : Slot b n) :
    cf31OrderedSlotEquiv b n s < cf31OrderedSlotEquiv b n t ↔ position s < position t := Iff.rfl

#print axioms cf31OrderedSlotEquiv_position
#print axioms cf31OrderedSlotEquiv_order
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
