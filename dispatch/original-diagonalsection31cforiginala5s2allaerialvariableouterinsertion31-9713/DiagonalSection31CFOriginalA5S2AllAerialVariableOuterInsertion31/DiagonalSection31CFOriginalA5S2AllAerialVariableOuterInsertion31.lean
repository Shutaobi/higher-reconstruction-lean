import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedRawDoubled31

/-! The graph-free all-aerial 3051 insertion may have more than two
real outer sites. Use their actual ordered labels with *variable*
real coordinates; positive affine normalization is not performed
here. At the integer-rank section this is literally the previously
checked no-Clean doubled insertion, not a new quotient model. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

def cf31A5OriginalVariableOuterDirection31
    (y : Fin (m-F.grounds.card+1) → ℝ) : CFRealOuterVertex31 F → CFRealPointDirection31 ℝ
  | .inl i => Fin.elim0 (Fin.cast (by rw [hAll,Finset.card_univ,Fintype.card_fin,Nat.sub_self]) i)
  | .inr j => ((y j,0),0)

def cf31A5OriginalVariableOuterPoint31
    (y : Fin (m-F.grounds.card+1) → ℝ) (x : CF31A5InnerAmbient31 F)
    (r : ℝ) (v : Vertex b m) : ℝ × ℝ :=
  (cfRealInsertPair31 F (cfActualRealFaceLabels31 F) (y (cfRealExactGroundMark31 F)) r 0 0
    (cf31A5OriginalUnqualifiedInnerDirection31 F ha x)
    (cf31A5OriginalVariableOuterDirection31 F hAll y) v).1

private theorem cf31A5OriginalVariableOuterPoint_face31
    (y : Fin (m-F.grounds.card+1) → ℝ) (x : CF31A5InnerAmbient31 F) (v : Vertex b m) :
    cf31A5OriginalVariableOuterPoint31 F ha hAll y x 0 v =
      (cf31A5OriginalVariableOuterDirection31 F hAll y
        (cfDecodeOutsideTarget31 F (cfActualRealFaceLabels31 F) v)).1 :=
  congrArg Prod.fst (cfRealInsertPair_face31 F (cfActualRealFaceLabels31 F)
    (y (cfRealExactGroundMark31 F)) 0
    (cf31A5OriginalUnqualifiedInnerDirection31 F ha x)
    (cf31A5OriginalVariableOuterDirection31 F hAll y) v rfl)

private theorem cf31A5OriginalVariableOuterPoint_insideZero31
    (y : Fin (m-F.grounds.card+1) → ℝ) (x : CF31A5InnerAmbient31 F)
    (v : Vertex b m) (hv : inside F.aerials F.grounds v) :
    cf31A5OriginalVariableOuterPoint31 F ha hAll y x 0 v =
      (y (cfRealExactGroundMark31 F),0) := by
  rw [cf31A5OriginalVariableOuterPoint_face31 F ha hAll y x v]
  simp only [cfDecodeOutsideTarget31,dif_pos hv]
  rfl

private theorem cf31A5OriginalVariableOuterPoint_outside31
    (y : Fin (m-F.grounds.card+1) → ℝ) (x : CF31A5InnerAmbient31 F) (r : ℝ)
    (j : {j : Fin m // j ∉ F.grounds}) :
    cf31A5OriginalVariableOuterPoint31 F ha hAll y x r (.inr j.val) =
      (y (cfRealExactGroundOutside31 F j),0) := by
  have hn : ¬ inside F.aerials F.grounds (.inr j.val) := j.property
  unfold cf31A5OriginalVariableOuterPoint31 cfRealInsertPair31
  simp only [cfRealInsertionTag31,dif_neg hn,Sum.elim_inr,cfDecodeOutsideTarget31]
  rfl

def cf31A5OriginalVariableOuterDoubled31 (y : Fin (m-F.grounds.card+1) → ℝ)
    (z : CF31A5PositiveAmbient31 F) : CFDoubleLabels31 b m → ℝ × ℝ
  | .inl i => cf31A5OriginalVariableOuterPoint31 F ha hAll y z.1 z.2 (.inl i)
  | .inr (.inl i) => bar (cf31A5OriginalVariableOuterPoint31 F ha hAll y z.1 z.2 (.inl i))
  | .inr (.inr i) => ((cf31A5OriginalVariableOuterPoint31 F ha hAll y z.1 z.2 (.inr i)).1,0)

def cf31A5OriginalDoubledQuotientRank31 :
    CFDoubleLabels31 b m → Fin (m-F.grounds.card+1)
  | .inl _ | .inr (.inl _) => cfRealExactGroundMark31 F
  | .inr (.inr j) =>
      if hj : j ∈ F.grounds then cfRealExactGroundMark31 F
      else cfRealExactGroundOutside31 F ⟨j,hj⟩

theorem cf31A5OriginalVariableOuterDoubled_zeroRead31
    (y : Fin (m-F.grounds.card+1) → ℝ) (x : CF31A5InnerAmbient31 F)
    (i : CFDoubleLabels31 b m) :
    cf31A5OriginalVariableOuterDoubled31 F ha hAll y (x,(0:ℝ)) i =
      (y (cf31A5OriginalDoubledQuotientRank31 F i),0) := by
  rcases i with i | (i | i)
  · exact cf31A5OriginalVariableOuterPoint_insideZero31 F ha hAll y x (.inl i)
      (by rw [hAll]; exact Finset.mem_univ _)
  · have h := cf31A5OriginalVariableOuterPoint_insideZero31 F ha hAll y x (.inl i)
      (by rw [hAll]; exact Finset.mem_univ _)
    change bar (cf31A5OriginalVariableOuterPoint31 F ha hAll y x 0 (.inl i)) =
      (y (cfRealExactGroundMark31 F),0)
    rw [h]
    exact Prod.ext rfl neg_zero
  · change ((cf31A5OriginalVariableOuterPoint31 F ha hAll y x 0 (.inr i)).1,0) = _
    by_cases hi : i ∈ F.grounds
    · rw [cf31A5OriginalVariableOuterPoint_insideZero31 F ha hAll y x (.inr i) hi]
      simp only [cf31A5OriginalDoubledQuotientRank31,dif_pos hi]
    · rw [cf31A5OriginalVariableOuterPoint_outside31 F ha hAll y x 0 ⟨i,hi⟩]
      simp only [cf31A5OriginalDoubledQuotientRank31,dif_neg hi]

theorem cf31A5OriginalVariableOuterDoubled_rankSection31
    (z : CF31A5PositiveAmbient31 F) :
    cf31A5OriginalVariableOuterDoubled31 F ha hAll (fun i => (i.val : ℝ)) z =
      cf31A5OriginalUnqualifiedRawDoubled31 F ha hAll z := by
  funext i
  rcases i with i | (i | i) <;> rfl

#print axioms cf31A5OriginalVariableOuterPoint31
#print axioms cf31A5OriginalVariableOuterDoubled_zeroRead31
#print axioms cf31A5OriginalVariableOuterDoubled_rankSection31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
