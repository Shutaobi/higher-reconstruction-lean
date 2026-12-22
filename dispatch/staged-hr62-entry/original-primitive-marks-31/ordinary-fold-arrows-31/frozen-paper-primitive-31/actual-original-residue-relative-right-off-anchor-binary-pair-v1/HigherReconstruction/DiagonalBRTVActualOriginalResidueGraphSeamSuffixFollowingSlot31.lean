import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixSlots31
import HigherReconstruction.DiagonalWalkNativeExactSlotFollowing31

/-! The next letter at a nonterminal position is read from the
same genuine native right suffix, once, before joining either
original prefix. The read does not choose a new right word. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {q : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S

def originalResidueGraphOffAnchorSuffixFollowing31 {X Y : S.supported.Obj}
    (A : Table.Walk (G) (.inr X) (.inl ())) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) (hi : i.val+1<nativeHochWalkLength31 U) :
    NativeHochWalkHead31 (originalResidueGraphOffAnchorSuffixSlot31 S A U i).tailWord :=
  NativeHochWalkHead31.map31 (Table.Graph.right (F))
    (NativeHochWalkSlot31.followingHead31 (nativeHochWalkSlotAt31 U i) hi)

theorem originalResidueGraphOffAnchorSuffixFollowing_same31 {B X Y : S.supported.Obj}
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) (hi : i.val+1<nativeHochWalkLength31 U) :
    (originalResidueGraphOffAnchorSuffixFollowing31 S
       (originalResidueGraphOldRightPrefix31 S V b P) U i hi).letter =
      (originalResidueGraphOffAnchorSuffixFollowing31 S
       (originalResidueGraphInsertedRightPrefix31 S V b P) U i hi).letter ∧
    (originalResidueGraphOffAnchorSuffixFollowing31 S
       (originalResidueGraphOldRightPrefix31 S V b P) U i hi).tailWord =
      (originalResidueGraphOffAnchorSuffixFollowing31 S
       (originalResidueGraphInsertedRightPrefix31 S V b P) U i hi).tailWord :=
  ⟨rfl,rfl⟩

#print axioms originalResidueGraphOffAnchorSuffixFollowing31
#print axioms originalResidueGraphOffAnchorSuffixFollowing_same31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
