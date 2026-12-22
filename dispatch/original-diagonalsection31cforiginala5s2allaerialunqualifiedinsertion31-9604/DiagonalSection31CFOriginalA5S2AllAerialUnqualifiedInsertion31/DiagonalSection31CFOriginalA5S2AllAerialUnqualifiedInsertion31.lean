import HigherReconstruction.HRMarkedCFRealOriginalInsertionPairs31
import HigherReconstruction.HRMarkedCFActualGroundRankRelative31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInternalEllipsoidSmooth31

/-! In the original 3051 affine insertion, install the actual
first-aerial inner coordinates and the ordered two-ground outer
coordinates without using the outer arc graph. The exterior real
position is the literal old retained rank, not a chosen anchor.
At this stage these are points in the original affine insertion,
not a chart of a compactification or proof of admissibility. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)

private theorem cf31A5OriginalNoOutsideAir31 (hAll : F.aerials = Finset.univ) :
    b+1-F.aerials.card = 0 := by
  rw [hAll,Finset.card_univ,Fintype.card_fin,Nat.sub_self]

def cf31A5OriginalGroundRankDirection31 (hAll : F.aerials = Finset.univ)
    (v : CFRealOuterVertex31 F) : CFRealPointDirection31 ℝ :=
  match v with
  | .inl i => Fin.elim0 (Fin.cast (cf31A5OriginalNoOutsideAir31 F hAll) i)
  | .inr j => (((j.val : ℝ),0),0)

/-- There are exactly zero outer aerial labels, by the old all-aerial
condition. The only outer coordinates are the actual real ranks. -/
theorem cf31A5OriginalRankDirection_mark31 (hAll : F.aerials = Finset.univ) :
    cf31A5OriginalGroundRankDirection31 F hAll (cfRealOuterMark31 F (cfActualRealFaceLabels31 F)) =
      ((((cfRealExactGroundMark31 F).val : ℝ),0),0) := rfl

def cf31A5OriginalUnqualifiedInnerDirection31 (ha : 0 < F.aerials.card)
    (x : CF31A5InnerAmbient31 F) (v : CFRealInnerVertex31 F) : CFRealPointDirection31 ℝ :=
  match v with
  | .inl i => (aerial x (Fin.cast (Nat.sub_add_cancel ha).symm i),0)
  | .inr j => ((x (.inr j),0),0)

def cf31A5OriginalUnqualifiedParentPoint31 (ha : 0 < F.aerials.card)
    (hAll : F.aerials = Finset.univ) (x : CF31A5InnerAmbient31 F) (r : ℝ) (v : Vertex b m) : ℝ × ℝ :=
  (cfRealInsertPair31 F (cfActualRealFaceLabels31 F)
    ((cfRealExactGroundMark31 F).val : ℝ) r 0 0
    (cf31A5OriginalUnqualifiedInnerDirection31 F ha x) (cf31A5OriginalGroundRankDirection31 F hAll) v).1

theorem cf31A5OriginalUnqualifiedParentPoint_zero31 (ha : 0 < F.aerials.card)
    (hAll : F.aerials = Finset.univ) (x : CF31A5InnerAmbient31 F) (v : Vertex b m) :
    cf31A5OriginalUnqualifiedParentPoint31 F ha hAll x 0 v =
      (cf31A5OriginalGroundRankDirection31 F hAll
        (cfDecodeOutsideTarget31 F (cfActualRealFaceLabels31 F) v)).1 :=
  congrArg Prod.fst (cfRealInsertPair_face31 F (cfActualRealFaceLabels31 F)
    ((cfRealExactGroundMark31 F).val : ℝ) 0
    (cf31A5OriginalUnqualifiedInnerDirection31 F ha x)
    (cf31A5OriginalGroundRankDirection31 F hAll) v
    (cf31A5OriginalRankDirection_mark31 F hAll))

theorem cf31A5OriginalUnqualifiedInside_zero31 (ha : 0 < F.aerials.card)
    (hAll : F.aerials = Finset.univ) (x : CF31A5InnerAmbient31 F) (v : Vertex b m) (hv : inside F.aerials F.grounds v) :
    cf31A5OriginalUnqualifiedParentPoint31 F ha hAll x 0 v =
      (((cfRealExactGroundMark31 F).val : ℝ),(0:ℝ)) := by
  rw [cf31A5OriginalUnqualifiedParentPoint_zero31 F ha hAll x v]
  simp only [cfDecodeOutsideTarget31,dif_pos hv]
  rfl

theorem cf31A5OriginalUnqualifiedOutsideGround31 (ha : 0 < F.aerials.card)
    (hAll : F.aerials = Finset.univ) (x : CF31A5InnerAmbient31 F) (r : ℝ) (j : {j : Fin m // j ∉ F.grounds}) :
    cf31A5OriginalUnqualifiedParentPoint31 F ha hAll x r (.inr j.val) =
      (((cfRealExactGroundOutside31 F j).val : ℝ),(0:ℝ)) := by
  have hn : ¬ inside F.aerials F.grounds (.inr j.val) := j.property
  unfold cf31A5OriginalUnqualifiedParentPoint31 cfRealInsertPair31
  simp only [cfRealInsertionTag31,dif_neg hn,Sum.elim_inr,cfDecodeOutsideTarget31]
  rfl

#print axioms cf31A5OriginalUnqualifiedParentPoint_zero31
#print axioms cf31A5OriginalUnqualifiedInside_zero31
#print axioms cf31A5OriginalUnqualifiedOutsideGround31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
