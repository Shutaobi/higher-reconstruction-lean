import HigherReconstruction.HRMarkedCFRealFaceMixedBlocks31

/-! Exact ordering in the original real-face Product. Distinct column
and row labels determine the only necessary permutation, obtained by
first using the actual chart columns then undoing the original parent
arc labelling. Mixed blocks do not become extra hypotheses. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace.Local
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
  (V : F.Local (K:=K))
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 145000


def cfRealActualBlockMatrix31 (x : (cfActualInnerFactor31 F L h).factor.X (K:=K)) (y : (cfActualOutsideFactor31 F L h).factor.X (K:=K)) : Matrix (CFRealActualAxes31 F L h) (CFRealActualAxes31 F L h) K :=
  Matrix.fromBlocks ((cfActualInnerFactor31 F L h).factor.rows x) 0 0 ((cfActualOutsideFactor31 F L h).factor.rows y)

def cfRealActualRowPermutation31 (C : CFRealFaceActualColumns31 F L h V) : Equiv.Perm (CFRealActualAxes31 F L h) :=
  C.axes.trans (cfRealActualAxes31 F L h).symm

omit [LinearOrder K] in
theorem cfRealActualRowPerm_read31 (C : CFRealFaceActualColumns31 F L h V) (i : (CFRealActualAxes31 F L h)) :
    (cfRealActualAxes31 F L h) (cfRealActualRowPermutation31 F L h V C i) = C.axes i :=
  (cfRealActualAxes31 F L h).apply_symm_apply (C.axes i)

theorem cfRealActualMatrix_diag31 (C : CFRealFaceActualColumns31 F L h V)
    (w : V.X) (x : (cfActualInnerFactor31 F L h).factor.X (K:=K)) (y : (cfActualOutsideFactor31 F L h).factor.X (K:=K))
    (ll : ∀ i j : (cfActualInnerFactor31 F L h).factor.Axis, V.rows w ((cfRealActualAxes31 F L h) (.inl i)) (C.axes (.inl j)) = ((cfActualInnerFactor31 F L h).factor.rows x) i j)
    (rr : ∀ i j : (cfActualOutsideFactor31 F L h).factor.Axis, V.rows w ((cfRealActualAxes31 F L h) (.inr i)) (C.axes (.inr j)) = ((cfActualOutsideFactor31 F L h).factor.rows y) i j) :
    (V.rows w).submatrix (cfRealActualAxes31 F L h) C.axes = cfRealActualBlockMatrix31 F L h x y := by
  apply Matrix.ext
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact ll i j
    | inr j => exact cfRealActualCrossInnerOuter31 F L h V C w i j
  | inr i =>
    cases j with
    | inl j => exact cfRealActualCrossOuterInner31 F L h V C w i j
    | inr j => exact rr i j

theorem cfRealActualProductRestriction31 (C : CFRealFaceActualColumns31 F L h V)
    (w : V.X) (x : (cfActualInnerFactor31 F L h).factor.X (K:=K)) (y : (cfActualOutsideFactor31 F L h).factor.X (K:=K))
    (ll : ∀ i j : (cfActualInnerFactor31 F L h).factor.Axis, V.rows w ((cfRealActualAxes31 F L h) (.inl i)) (C.axes (.inl j)) = ((cfActualInnerFactor31 F L h).factor.rows x) i j)
    (rr : ∀ i j : (cfActualOutsideFactor31 F L h).factor.Axis, V.rows w ((cfRealActualAxes31 F L h) (.inr i)) (C.axes (.inr j)) = ((cfActualOutsideFactor31 F L h).factor.rows y) i j) :
    (V.rows w).submatrix C.axes C.axes =
      (cfRealActualBlockMatrix31 F L h x y).submatrix (cfRealActualRowPermutation31 F L h V C) id := by
  apply Matrix.ext
  intro i j
  have e := congrArg
    (fun M : Matrix (CFRealActualAxes31 F L h) (CFRealActualAxes31 F L h) K => M (cfRealActualRowPermutation31 F L h V C i) j)
    (cfRealActualMatrix_diag31 F L h V C w x y ll rr)
  simpa only [Matrix.submatrix_apply,cfRealActualRowPerm_read31,id_eq] using e

#print axioms cfRealActualRowPerm_read31
#print axioms cfRealActualMatrix_diag31
#print axioms cfRealActualProductRestriction31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace.Local
