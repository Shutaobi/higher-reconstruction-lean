import D5ActualOriginalVVCanonicalResidueXLocalization

/-! The exact old overlap isomorphism carries the SAME distinguished
X′ principal open to the SAME principal open on the other pivot.
It reads back X′ and v on these two further-open rings, so the
relative residue is compared in a genuinely identical chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
open W4Universal UniversalResidual UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (r s : Fin 5) (hrs : r ≤ s)

private theorem originalSwitchedResiduePowers_map :
    (Submonoid.powers (originalSwitchedResidueX K r (changingSlots r s))).map
      (originalSwitchedPivotTransition K r s hrs).toMonoidHom =
      Submonoid.powers (originalSwitchedResidueX K s (changingSlots r s)) := by
  rw [Submonoid.map_powers]
  change Submonoid.powers (originalSwitchedPivotTransition K r s hrs
    (originalSwitchedResidueX K r (changingSlots r s))) = _
  rw [originalSwitchedResidueX_transition]

def originalSwitchedResidueXOpenTransition :
    OriginalSwitchedResidueXOpen K r (changingSlots r s) ≃+*
      OriginalSwitchedResidueXOpen K s (changingSlots r s) :=
  IsLocalization.ringEquivOfRingEquiv
    (OriginalSwitchedResidueXOpen K r (changingSlots r s))
    (OriginalSwitchedResidueXOpen K s (changingSlots r s))
    (originalSwitchedPivotTransition K r s hrs)
    (originalSwitchedResiduePowers_map K r s hrs)

theorem originalSwitchedResidueXOpenTransition_mk
    (a : SwitchedPivot K r (changingSlots r s)) :
    originalSwitchedResidueXOpenTransition K r s hrs
      (originalSwitchedResidueXOpenRead K r (changingSlots r s) a) =
      originalSwitchedResidueXOpenRead K s (changingSlots r s)
        (originalSwitchedPivotTransition K r s hrs a) :=
  IsLocalization.ringEquivOfRingEquiv_eq
    (S := OriginalSwitchedResidueXOpen K r (changingSlots r s))
    (Q := OriginalSwitchedResidueXOpen K s (changingSlots r s))
    (originalSwitchedResiduePowers_map K r s hrs) a

theorem originalSwitchedResidueXOpenTransition_X :
    originalSwitchedResidueXOpenTransition K r s hrs
      (originalSwitchedResidueXOpenRead K r (changingSlots r s)
        (originalSwitchedResidueX K r (changingSlots r s))) =
      originalSwitchedResidueXOpenRead K s (changingSlots r s)
        (originalSwitchedResidueX K s (changingSlots r s)) := by
  rw [originalSwitchedResidueXOpenTransition_mk, originalSwitchedResidueX_transition]

theorem originalSwitchedResidueXOpenTransition_V :
    originalSwitchedResidueXOpenTransition K r s hrs
      (originalSwitchedResidueXOpenRead K r (changingSlots r s)
        (originalSwitchedResidueV K r (changingSlots r s))) =
      originalSwitchedResidueXOpenRead K s (changingSlots r s)
        (originalSwitchedResidueV K s (changingSlots r s)) := by
  rw [originalSwitchedResidueXOpenTransition_mk, originalSwitchedResidueV_transition]

#print axioms originalSwitchedResidueXOpenTransition_mk
#print axioms originalSwitchedResidueXOpenTransition_X
#print axioms originalSwitchedResidueXOpenTransition_V
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
end
