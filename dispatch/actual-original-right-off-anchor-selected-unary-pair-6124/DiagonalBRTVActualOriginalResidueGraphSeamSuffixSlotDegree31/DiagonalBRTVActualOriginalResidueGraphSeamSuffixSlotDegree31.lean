import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamSuffixSlots31

/-! The actual prefixes of an off-anchor right slot differ by
the one degree-zero seam letter. Its suspended weight is −1.
The proof uses the exact native right slot prefix on both sides. -/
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

abbrev originalResidueGraphOffAnchorOldSlot31 {B X Y : S.supported.Obj}
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) :=
  originalResidueGraphOffAnchorSuffixSlot31 S (originalResidueGraphOldRightPrefix31 S V b P) U i

abbrev originalResidueGraphOffAnchorInsertedSlot31 {B X Y : S.supported.Obj}
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) :=
  originalResidueGraphOffAnchorSuffixSlot31 S (originalResidueGraphInsertedRightPrefix31 S V b P) U i

theorem originalResidueGraphOffAnchor_slot_degree31 {B X Y : S.supported.Obj}
    (V : Table.Walk (G) (.inl ()) (.inl ())) (b : (S.supported.dg.hom B (K₀)).X q)
    (P : Table.Walk S.supported.dg X B) (U : Table.Walk S.supported.dg Y X)
    (i : Fin (nativeHochWalkLength31 U)) (r : ℤ) :
    (originalResidueGraphOffAnchorOldSlot31 S V b P U i).headWord.deg+(r-1) =
      (originalResidueGraphOffAnchorInsertedSlot31 S V b P U i).headWord.deg+r := by
  let T := (nativeHochWalkSlotAt31 U i).headWord.map (Table.Graph.right (F))
  change ((originalResidueGraphOldRightPrefix31 S V b P).append T).deg+(r-1) =
    ((originalResidueGraphInsertedRightPrefix31 S V b P).append T).deg+r
  simp only [originalResidueGraphOldRightPrefix31,originalResidueGraphInsertedRightPrefix31,
    deg_append,deg_cons]
  omega

#print axioms originalResidueGraphOffAnchor_slot_degree31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
