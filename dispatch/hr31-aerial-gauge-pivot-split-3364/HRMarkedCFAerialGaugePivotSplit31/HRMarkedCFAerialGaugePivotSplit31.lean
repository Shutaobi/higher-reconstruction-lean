import HigherReconstruction.HRMarkedCFAffineDomain31

/-! Exact two coordinate slots of the variable aerial used as
new pivot, and the complementary original chart slots. No
alternative coordinate dimensions or unordered chart models. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Classical
variable {b m : ℕ} (i : Fin b)
set_option maxHeartbeats 800000

def cfCFAerialPivotSlot31 (j : Fin 2) : Slot b m :=
  .inl (i,decide (j=1))

theorem cfCFAerialPivotSlot_injective31 :
    Function.Injective (cfCFAerialPivotSlot31 (m:=m) i) := by
  intro j l e
  fin_cases j <;> fin_cases l <;> simp_all [cfCFAerialPivotSlot31]

def CFAerialPivotComplement31 := {j : Slot b m // ∀ r, j ≠ cfCFAerialPivotSlot31 i r}

def cfCFAerialPivotSplit31 : Fin 2 ⊕ CFAerialPivotComplement31 (m:=m) i ≃ Slot b m :=
  Equiv.ofBijective (Sum.elim (cfCFAerialPivotSlot31 i) Subtype.val) <| by
    constructor
    · rintro (j | j) (l | l) h
      · exact congrArg Sum.inl (cfCFAerialPivotSlot_injective31 i h)
      · exact (l.property j h.symm).elim
      · exact (j.property l h).elim
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro j
      by_cases h : ∃ k, j = cfCFAerialPivotSlot31 i k
      · obtain ⟨k,e⟩ := h
        exact ⟨.inl k,e.symm⟩
      · exact ⟨.inr ⟨j, fun k e => h ⟨k,e⟩⟩,rfl⟩

theorem cfCFAerialPivotSplit_inl31 (j : Fin 2) :
    cfCFAerialPivotSplit31 (m:=m) i (.inl j) = cfCFAerialPivotSlot31 i j := rfl

theorem cfCFAerialPivotSplit_inr31 (j : CFAerialPivotComplement31 (m:=m) i) :
    cfCFAerialPivotSplit31 i (.inr j) = j.val := rfl

#print axioms cfCFAerialPivotSlot_injective31
#print axioms cfCFAerialPivotSplit_inl31
#print axioms cfCFAerialPivotSplit_inr31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
