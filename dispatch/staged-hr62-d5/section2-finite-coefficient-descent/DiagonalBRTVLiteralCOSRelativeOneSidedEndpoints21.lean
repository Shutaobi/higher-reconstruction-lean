import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOneSidedGenerators21
import HigherReconstruction.LQProof

/-! Endpoint tests for the same original directed coordinate. The matrix test
kills forbidden/non-singleton generators and sees a local identity at an
endpoint only. No stability under the original cobar differential is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open scoped Classical
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeSingleBlockCoord_path_ends21 {r s : Slot.{0}}
    {a : Sigma (relativeRawDegreeIndex21 S)} {b : NonemptyBlock21 (relativeRawDegreeIndex21 S)}
    (hp : S.matrixIncidence.Path r s (relativeOldBlock21 S b)) (hx : b.val = [a]) :
    r = S.matrixIncidence.source ((relativeRawLabelEquiv21 S).symm a) ∧
      s = S.matrixIncidence.target ((relativeRawLabelEquiv21 S).symm a) := by
  let x := (relativeRawLabelEquiv21 S).symm a
  have hread : relativeOldBlock21 S b = [x] :=
    congrArg (List.map (relativeRawLabelEquiv21 S).symm) hx
  have p₀ : S.matrixIncidence.Path r s [x] := hread ▸ hp
  have p₁ : S.matrixIncidence.Path (S.matrixIncidence.source x)
      (S.matrixIncidence.target x) [x] := .cons rfl rfl (.nil _)
  exact FiniteTw.Composable.ends p₀ p₁ (List.cons_ne_nil _ _)

variable (K : Type) [Field K]

private theorem relativeSingleBlockCoord_leftFixed21 {r s i : Slot.{0}}
    {a : Sigma (relativeRawDegreeIndex21 S)} {b : NonemptyBlock21 (relativeRawDegreeIndex21 S)}
    (hp : S.matrixIncidence.Path r s (relativeOldBlock21 S b))
    (ha : S.matrixIncidence.source ((relativeRawLabelEquiv21 S).symm a) = i) :
    (if r = i then (1 : K) else 0) * relativeSingleBlockCoord21 S K a b =
      relativeSingleBlockCoord21 S K a b := by
  by_cases hb : b.val = [a]
  · rw [if_pos ((relativeSingleBlockCoord_path_ends21 S hp hb).1.trans ha),one_mul]
  · simp only [relativeSingleBlockCoord21,if_neg hb,mul_zero]

private theorem relativeSingleBlockCoord_rightFixed21 {r s j : Slot.{0}}
    {a : Sigma (relativeRawDegreeIndex21 S)} {b : NonemptyBlock21 (relativeRawDegreeIndex21 S)}
    (hp : S.matrixIncidence.Path r s (relativeOldBlock21 S b))
    (ha : S.matrixIncidence.target ((relativeRawLabelEquiv21 S).symm a) = j) :
    relativeSingleBlockCoord21 S K a b * (if s = j then (1 : K) else 0) =
      relativeSingleBlockCoord21 S K a b := by
  by_cases hb : b.val = [a]
  · rw [if_pos ((relativeSingleBlockCoord_path_ends21 S hp hb).2.trans ha),mul_one]
  · simp only [relativeSingleBlockCoord21,if_neg hb,zero_mul]

theorem relativeOneSidedCoord_mk_mul21 (a b c d e f : K) :
    cosUpperMk21 K K a b c * cosUpperMk21 K K d e f =
      cosUpperMk21 K K (a*d) (a*e+b*f) (c*f) := by
  apply cosUpperEntry_ext21 K K
  · simp only [map_mul,cosUpperLeft_mk21]
  · simp only [cosUpperOff_mul21,cosUpperLeft_mk21,cosUpperOff_mk21,cosUpperRight_mk21]
  · simp only [map_mul,cosUpperRight_mk21]

theorem relativeOneSidedBlockCoord_left21 (i j : Slot.{0}) (hij : i ≠ j)
    (n : ℤ) (a : S.rankIdx i j n) {r s : Slot.{0}}
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (hp : S.matrixIncidence.Path r s (relativeOldBlock21 S b)) :
    relativeOneSidedBlockCoord21 S K i j n a (unitBlock21 (relativeRawUnitLetter21 S r)) *
      relativeOneSidedBlockCoord21 S K i j n a b =
        relativeOneSidedBlockCoord21 S K i j n a b := by
  have hu (z : Slot.{0}) :
      S.matrixIncidence.source ((relativeRawLabelEquiv21 S).symm (relativeRawUnitLetter21 S z)) = z :=
    congrArg S.matrixIncidence.source ((relativeRawLabelEquiv21 S).symm_apply_apply (S.unitLabel z))
  have ha : S.matrixIncidence.source
      ((relativeRawLabelEquiv21 S).symm (relativeRawLetter21 S i j n a)) = i :=
    congrArg S.matrixIncidence.source (relativeRawLetter_read21 S i j n a)
  rw [relativeOneSidedBlockCoord_vertex21 S K i j hij n a r]
  simp only [relativeOneSidedBlockCoord21,relativeOneSidedCoord_mk_mul21,zero_mul,add_zero,
    relativeSingleBlockCoord_leftFixed21 S K hp (hu i),
    relativeSingleBlockCoord_leftFixed21 S K hp ha,
    relativeSingleBlockCoord_leftFixed21 S K hp (hu j)]

theorem relativeOneSidedBlockCoord_right21 (i j : Slot.{0}) (hij : i ≠ j)
    (n : ℤ) (a : S.rankIdx i j n) {r s : Slot.{0}}
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (hp : S.matrixIncidence.Path r s (relativeOldBlock21 S b)) :
    relativeOneSidedBlockCoord21 S K i j n a b *
      relativeOneSidedBlockCoord21 S K i j n a (unitBlock21 (relativeRawUnitLetter21 S s)) =
        relativeOneSidedBlockCoord21 S K i j n a b := by
  have hu (z : Slot.{0}) :
      S.matrixIncidence.target ((relativeRawLabelEquiv21 S).symm (relativeRawUnitLetter21 S z)) = z :=
    congrArg S.matrixIncidence.target ((relativeRawLabelEquiv21 S).symm_apply_apply (S.unitLabel z))
  have ha : S.matrixIncidence.target
      ((relativeRawLabelEquiv21 S).symm (relativeRawLetter21 S i j n a)) = j :=
    congrArg S.matrixIncidence.target (relativeRawLetter_read21 S i j n a)
  rw [relativeOneSidedBlockCoord_vertex21 S K i j hij n a s]
  simp only [relativeOneSidedBlockCoord21,relativeOneSidedCoord_mk_mul21,mul_zero,zero_add,
    relativeSingleBlockCoord_rightFixed21 S K hp (hu i),
    relativeSingleBlockCoord_rightFixed21 S K hp ha,
    relativeSingleBlockCoord_rightFixed21 S K hp (hu j)]

theorem relativeOneSidedBlockCoord_off21 (i j : Slot.{0}) (n : ℤ) (a : S.rankIdx i j n)
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (hp : ¬ ∃ r s, S.matrixIncidence.Path r s (relativeOldBlock21 S b)) :
    relativeOneSidedBlockCoord21 S K i j n a b = 0 := by
  have hz (v : Sigma (relativeRawDegreeIndex21 S)) : relativeSingleBlockCoord21 S K v b = 0 := by
    unfold relativeSingleBlockCoord21
    apply if_neg
    intro hb
    let x := (relativeRawLabelEquiv21 S).symm v
    have hread : relativeOldBlock21 S b = [x] :=
      congrArg (List.map (relativeRawLabelEquiv21 S).symm) hb
    have p : S.matrixIncidence.Path (S.matrixIncidence.source x)
        (S.matrixIncidence.target x) [x] := .cons rfl rfl (.nil _)
    exact hp ⟨_,_, hread.symm ▸ p⟩
  simp only [relativeOneSidedBlockCoord21,hz,cosUpperMk_zero21]

theorem relativeOneSidedBlockCoord_high21 (i j : Slot.{0}) (n : ℤ) (a : S.rankIdx i j n)
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S)) (hb : 2 ≤ b.val.length) :
    relativeOneSidedBlockCoord21 S K i j n a b = 0 := by
  simp only [relativeOneSidedBlockCoord21,relativeSingleBlockCoord_long_zero21 S K _ b hb,
    cosUpperMk_zero21]

#print axioms relativeSingleBlockCoord_path_ends21
#print axioms relativeOneSidedCoord_mk_mul21
#print axioms relativeOneSidedBlockCoord_left21
#print axioms relativeOneSidedBlockCoord_right21
#print axioms relativeOneSidedBlockCoord_off21
#print axioms relativeOneSidedBlockCoord_high21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
