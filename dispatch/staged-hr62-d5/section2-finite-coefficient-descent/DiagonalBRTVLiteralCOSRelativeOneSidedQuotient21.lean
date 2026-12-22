import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOneSidedEndpoints21

/-! The coordinate test descends through the six ordinary relations of exactly
the original relative RingQuot. It factors the original μ, but is not a dg
representation and is not used as a new target for BRTV. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open scoped Classical
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

private theorem relativeVertexIndicator_square21 (r i : Slot.{0}) :
    (if r = i then (1 : K) else 0) * (if r = i then 1 else 0) =
      if r = i then 1 else 0 := by
  by_cases h : r = i <;> simp [h]

private theorem relativeVertexIndicator_disjoint21 (r s i : Slot.{0}) (hrs : r ≠ s) :
    (if r = i then (1 : K) else 0) * (if s = i then 1 else 0) = 0 := by
  by_cases h : r = i
  · have hs : s ≠ i := fun h' => hrs (h.trans h'.symm)
    rw [if_neg hs,mul_zero]
  · rw [if_neg h,zero_mul]

theorem relativeOneSidedRawCoord_respectsRel21 (i j : Slot.{0}) (hij : i ≠ j)
    (n : ℤ) (a : S.rankIdx i j n) {x y : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (r : RelativeNormalBlockRel21 S K x y) :
    relativeOneSidedRawCoord21 S K i j n a x = relativeOneSidedRawCoord21 S K i j n a y := by
  cases r with
  | vertex t =>
    simp only [map_mul,relativeOneSidedRawCoord_atom21,
      relativeOneSidedBlockCoord_vertex21 S K i j hij n a,relativeOneSidedCoord_mk_mul21,
      relativeVertexIndicator_square21 K,mul_zero,zero_mul,add_zero]
  | orthogonal r s hrs =>
    simp only [map_mul,map_zero,relativeOneSidedRawCoord_atom21,
      relativeOneSidedBlockCoord_vertex21 S K i j hij n a,relativeOneSidedCoord_mk_mul21,
      relativeVertexIndicator_disjoint21 K r s _ hrs,mul_zero,zero_mul,add_zero,cosUpperMk_zero21]
  | left r s b hp =>
    simpa only [map_mul,relativeOneSidedRawCoord_atom21,relativeOneSidedRawCoord_block21] using
      relativeOneSidedBlockCoord_left21 S K i j hij n a b hp
  | right r s b hp =>
    simpa only [map_mul,relativeOneSidedRawCoord_atom21,relativeOneSidedRawCoord_block21] using
      relativeOneSidedBlockCoord_right21 S K i j hij n a b hp
  | off b hp =>
    rw [relativeOneSidedRawCoord_block21,map_zero,relativeOneSidedBlockCoord_off21 S K i j n a b hp]
  | high r b hu hb =>
    rw [relativeOneSidedRawCoord_block21,map_zero,relativeOneSidedBlockCoord_high21 S K i j n a b hb]

def relativeOneSidedCoord21 (i j : Slot.{0}) (hij : i ≠ j) (n : ℤ) (a : S.rankIdx i j n) :
    RelativeNormalBlockAlgebra21 S K →ₐ[K] CosUpper21 K K :=
  RingQuot.liftAlgHom K ⟨relativeOneSidedRawCoord21 S K i j n a,
    fun _ _ r => relativeOneSidedRawCoord_respectsRel21 S K i j hij n a r⟩

theorem relativeOneSidedCoord_mk21 (i j : Slot.{0}) (hij : i ≠ j) (n : ℤ)
    (a : S.rankIdx i j n) (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    relativeOneSidedCoord21 S K i j hij n a (relativeNormalBlockMk21 S K x) =
      relativeOneSidedRawCoord21 S K i j n a x := by
  change relativeOneSidedCoord21 S K i j hij n a
    (RingQuot.mkAlgHom K (RelativeNormalBlockRel21 S K) x) = _
  rw [relativeOneSidedCoord21,RingQuot.liftAlgHom_mkAlgHom_apply]

theorem relativeOneSidedCoord_readArrow21 (i j : Slot.{0}) (hij : i ≠ j) (n : ℤ)
    (a b : S.rankIdx i j n) :
    cosUpperOff21 K K (relativeOneSidedCoord21 S K i j hij n a
      (relativeNormalBlockMk21 S K (bareCobOneBlock21 K [relativeRawLetter21 S i j n b]))) =
        if b = a then 1 else 0 := by
  rw [relativeOneSidedCoord_mk21,relativeOneSidedRawCoord_atom21,relativeOneSidedBlockCoord_arrow21]

theorem relativeOneSidedCoord_readVertex21 (i j : Slot.{0}) (hij : i ≠ j) (n : ℤ)
    (a : S.rankIdx i j n) (r : Slot.{0}) :
    relativeOneSidedCoord21 S K i j hij n a
      (relativeNormalBlockMk21 S K (bareCobOneBlock21 K [relativeRawUnitLetter21 S r])) =
        cosUpperMk21 K K (if r = i then 1 else 0) 0 (if r = j then 1 else 0) := by
  rw [relativeOneSidedCoord_mk21,relativeOneSidedRawCoord_atom21,
    relativeOneSidedBlockCoord_vertex21 S K i j hij n a r]

#print axioms relativeOneSidedRawCoord_respectsRel21
#print axioms relativeOneSidedCoord21
#print axioms relativeOneSidedCoord_mk21
#print axioms relativeOneSidedCoord_readArrow21
#print axioms relativeOneSidedCoord_readVertex21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
