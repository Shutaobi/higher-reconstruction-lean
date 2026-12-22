import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixFollowingSlot31

/-! Read the genuine product of the two chosen right letters
under the very same right embedding. The successor is taken
from the original nonterminal tail, not independently chosen. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R)
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S

theorem originalResidueGraphOffAnchor_rightLetters_product31 {X Y : S.supported.Obj}
    (A : Table.Walk (G) (.inr X) (.inl ())) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) (hi : i.val+1<nativeHochWalkLength31 U) :
    let a := nativeHochWalkSlotAt31 U i
    let c := NativeHochWalkSlot31.followingHead31 a hi
    let a₀ := originalResidueGraphOffAnchorSuffixSlot31 S A U i
    let c₀ := originalResidueGraphOffAnchorSuffixFollowing31 S A U i hi
    (G).m (a:=c₀.middle) (b:=a₀.sourceLabel) (c:=a₀.targetLabel)
        (rfl : a.degree+c.degree=a.degree+c.degree) a₀.letter c₀.letter =
      (Table.Graph.right (F)).push c.middle a.targetLabel (a.degree+c.degree)
        (S.supported.dg.m (a:=c.middle) (b:=a.sourceLabel) (c:=a.targetLabel) rfl a.letter c.letter) := by
  intro a c a₀ c₀
  exact (Table.Graph.map_mul (Table.Graph.right (F))
    (rfl : a.degree+c.degree=a.degree+c.degree) a.letter c.letter).symm

#print axioms originalResidueGraphOffAnchor_rightLetters_product31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
