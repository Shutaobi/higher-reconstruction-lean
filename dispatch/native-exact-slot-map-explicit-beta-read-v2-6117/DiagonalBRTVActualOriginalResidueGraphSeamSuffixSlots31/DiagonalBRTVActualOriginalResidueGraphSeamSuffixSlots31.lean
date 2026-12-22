import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixLengths31
import HigherReconstruction.DiagonalWalkNativeExactSlotRead31

/-! Read a single slot in the original right suffix, then rejoin
the two literal prefixes around it. The before/after graphs use
the very same arrow value and the same following suffix. There
is no selection of a surrogate word or assembly of a homotopy. -/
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

def originalResidueGraphOffAnchorSuffixSlot31 {X Y : S.supported.Obj}
    (A : Table.Walk (G) (.inr X) (.inl ())) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) :
    NativeHochWalkSlot31 (A.append (U.map (Table.Graph.right (F))))
      (nativeHochWalkLength31 A+i.val) :=
  NativeHochWalkSlot31.prepend31 A
    (NativeHochWalkSlot31.map31 (Table.Graph.right (F)) (nativeHochWalkSlotAt31 U i))

theorem originalResidueGraphOffAnchorSuffixSlot_same31 {B X Y : S.supported.Obj}
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) :
    (originalResidueGraphOffAnchorSuffixSlot31 S
       (originalResidueGraphOldRightPrefix31 S V b P) U i).letter =
      (originalResidueGraphOffAnchorSuffixSlot31 S
       (originalResidueGraphInsertedRightPrefix31 S V b P) U i).letter ∧
    (originalResidueGraphOffAnchorSuffixSlot31 S
       (originalResidueGraphOldRightPrefix31 S V b P) U i).tailWord =
      (originalResidueGraphOffAnchorSuffixSlot31 S
       (originalResidueGraphInsertedRightPrefix31 S V b P) U i).tailWord :=
  ⟨rfl,rfl⟩

#print axioms originalResidueGraphOffAnchorSuffixSlot31
#print axioms originalResidueGraphOffAnchorSuffixSlot_same31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
