import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawIntegralRelations21

/-! Actual degree images in the same ordinary relative quotient and the
literal endpoint read on a homogeneous arrow. Calling these images a direct
sum grading still needs an independent directness/exhaustivity proof. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeNormalIntegralImage21 (n : ℤ) : Submodule K (RelativeNormalBlockAlgebra21 S K) :=
  (rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) n).map (relativeNormalBlockMk21 S K).toLinearMap

theorem relativeNormalIntegralImage_mk21 {n : ℤ}
    {x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)}
    (hx : x ∈ rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) n) :
    relativeNormalBlockMk21 S K x ∈ relativeNormalIntegralImage21 S K n :=
  Submodule.mem_map.mpr ⟨x,hx,rfl⟩

theorem relativeNormalIntegralImage_one21 :
    (1 : RelativeNormalBlockAlgebra21 S K) ∈ relativeNormalIntegralImage21 S K 0 := by
  have hx : (1 : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) ∈
      rawCobIntegralPiece21 K (relativeRawDegreeIndex21 S) 0 := by
    simpa only [rawCobBlockWord21,rawCobBlockWeight21,List.map_nil,List.prod_nil,List.sum_nil] using
      rawCobIntegralPiece_word21 (k:=K) (J:=relativeRawDegreeIndex21 S) []
  have h := relativeNormalIntegralImage_mk21 S K hx
  rwa [map_one] at h

theorem relativeNormalIntegralImage_mul21 {p q : ℤ} {x y : RelativeNormalBlockAlgebra21 S K}
    (hx : x ∈ relativeNormalIntegralImage21 S K p) (hy : y ∈ relativeNormalIntegralImage21 S K q) :
    x*y ∈ relativeNormalIntegralImage21 S K (p+q) := by
  obtain ⟨u,hu,eu⟩ := Submodule.mem_map.mp hx
  obtain ⟨v,hv,ev⟩ := Submodule.mem_map.mp hy
  change relativeNormalBlockMk21 S K u = x at eu
  change relativeNormalBlockMk21 S K v = y at ev
  rw [← eu,← ev,← map_mul]
  exact relativeNormalIntegralImage_mk21 S K (rawCobIntegralPiece_mul21 hu hv)

theorem relativeNormalIntegralImage_vertex21 (i : Slot.{0}) :
    relativeNormalBlockMk21 S K (bareCobOneBlock21 K [relativeRawUnitLetter21 S i]) ∈
      relativeNormalIntegralImage21 S K 0 :=
  relativeNormalIntegralImage_mk21 S K (relativeRawIntegralPiece_vertex21 S K i)

theorem relativeNormalIntegralImage_onPath21 {i j : Slot.{0}}
    {b : NonemptyBlock21 (relativeRawDegreeIndex21 S)}
    (hp : S.matrixIncidence.Path i j (relativeOldBlock21 S b)) :
    let μ := relativeNormalBlockMk21 S K
    let x := μ (bareBlock21 K b)
    x ∈ relativeNormalIntegralImage21 S K (rawCobGeneratorWeight21 b) ∧
      μ (bareCobOneBlock21 K [relativeRawUnitLetter21 S i]) * x = x ∧
      x * μ (bareCobOneBlock21 K [relativeRawUnitLetter21 S j]) = x := by
  have hl := relativeNormalBlockMk_rel21 S K (.left i j b hp)
  have hr := relativeNormalBlockMk_rel21 S K (.right i j b hp)
  rw [map_mul] at hl hr
  exact ⟨relativeNormalIntegralImage_mk21 S K (relativeRawIntegralPiece_block21 S K b),hl,hr⟩

theorem relativeNormalIntegralImage_atom21 (i j : Slot.{0}) (n : ℤ) (a : S.rankIdx i j n) :
    let μ := relativeNormalBlockMk21 S K
    let x := μ (bareCobOneBlock21 K [relativeRawLetter21 S i j n a])
    x ∈ relativeNormalIntegralImage21 S K n ∧
      μ (bareCobOneBlock21 K [relativeRawUnitLetter21 S i]) * x = x ∧
      x * μ (bareCobOneBlock21 K [relativeRawUnitLetter21 S j]) = x := by
  let b := unitBlock21 (relativeRawLetter21 S i j n a)
  have hb : bareCobOneBlock21 K [relativeRawLetter21 S i j n a] = bareBlock21 K b := by
    dsimp only [b]
    rw [bareCobOneBlock21,dif_neg (List.cons_ne_nil _ _),unitBlock21]
  have p : S.matrixIncidence.Path i j (relativeOldBlock21 S b) := by
    change S.matrixIncidence.Path i j [(relativeRawLabelEquiv21 S).symm (relativeRawLetter21 S i j n a)]
    rw [relativeRawLetter_read21 S i j n a]
    exact .cons rfl rfl (.nil _)
  have hW : rawCobGeneratorWeight21 b = n := relativeRawPlacedWeight21 S i j n a
  have h := relativeNormalIntegralImage_onPath21 S K p
  dsimp only at h ⊢
  rw [hb]
  rwa [hW] at h

#print axioms relativeNormalIntegralImage_mk21
#print axioms relativeNormalIntegralImage_one21
#print axioms relativeNormalIntegralImage_mul21
#print axioms relativeNormalIntegralImage_vertex21
#print axioms relativeNormalIntegralImage_onPath21
#print axioms relativeNormalIntegralImage_atom21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
