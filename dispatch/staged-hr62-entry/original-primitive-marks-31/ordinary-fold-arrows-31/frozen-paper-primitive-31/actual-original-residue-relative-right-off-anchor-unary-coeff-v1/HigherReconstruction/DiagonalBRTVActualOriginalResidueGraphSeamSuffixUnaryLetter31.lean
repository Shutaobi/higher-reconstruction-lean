import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixSlots31

/-! The derivative of the selected original right letter is read
by the exact same right embedding. This is a homogeneous
coefficient identity, not a statement about a homotopy. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R)
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S

theorem originalResidueGraphOffAnchor_rightLetter_d31 {X Y : S.supported.Obj}
    (A : Table.Walk (G) (.inr X) (.inl ())) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) :
    let a := nativeHochWalkSlotAt31 U i
    let w := originalResidueGraphOffAnchorSuffixSlot31 S A U i
    ((G).hom w.sourceLabel w.targetLabel).d w.degree w.letter =
      (Table.Graph.right (F)).push a.sourceLabel a.targetLabel (a.degree+1)
        ((S.supported.dg.hom a.sourceLabel a.targetLabel).d a.degree a.letter) := by
  intro a w
  exact ((Table.Graph.right (F)).arrow.f a.sourceLabel a.targetLabel).comm a.degree a.letter

#print axioms originalResidueGraphOffAnchor_rightLetter_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
