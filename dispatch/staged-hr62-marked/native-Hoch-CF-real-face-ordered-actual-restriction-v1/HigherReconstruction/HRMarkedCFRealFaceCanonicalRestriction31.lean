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

local notation "S" => (cfActualInnerFactor31 F L h).factor
local notation "T" => (cfActualOutsideFactor31 F L h).factor
local notation "R" => cfRealActualAxes31 F L h
local notation "I" => CFRealActualAxes31 F L h

def cfRealActualBlockMatrix31 (x : S.X (K:=K)) (y : T.X (K:=K)) : Matrix I I K :=
  Matrix.fromBlocks (S.rows x) 0 0 (T.rows y)

def cfRealActualRowPermutation31 (C : CFRealFaceActualColumns31 F L h V) : Equiv.Perm I :=
  C.axes.trans R.symm

theorem cfRealActualRowPerm_read31 (C : CFRealFaceActualColumns31 F L h V) (i : I) :
    R (cfRealActualRowPermutation31 F L h V C i) = C.axes i :=
  R.apply_symm_apply (C.axes i)

theorem cfRealActualMatrix_diag31 (C : CFRealFaceActualColumns31 F L h V)
    (w : V.X) (x : S.X (K:=K)) (y : T.X (K:=K))
    (ll : ∀ i j : S.Axis, V.rows w (R (.inl i)) (C.axes (.inl j)) = (S.rows x) i j)
    (rr : ∀ i j : T.Axis, V.rows w (R (.inr i)) (C.axes (.inr j)) = (T.rows y) i j) :
    (V.rows w).submatrix R C.axes = cfRealActualBlockMatrix31 F L h x y := by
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
    (w : V.X) (x : S.X (K:=K)) (y : T.X (K:=K))
    (ll : ∀ i j : S.Axis, V.rows w (R (.inl i)) (C.axes (.inl j)) = (S.rows x) i j)
    (rr : ∀ i j : T.Axis, V.rows w (R (.inr i)) (C.axes (.inr j)) = (T.rows y) i j) :
    (V.rows w).submatrix C.axes C.axes =
      (cfRealActualBlockMatrix31 F L h x y).submatrix (cfRealActualRowPermutation31 F L h V C) id := by
  apply Matrix.ext
  intro i j
  have e := congrArg
    (fun M : Matrix I I K => M (cfRealActualRowPermutation31 F L h V C i) j)
    (cfRealActualMatrix_diag31 F L h V C w x y ll rr)
  simpa only [Matrix.submatrix_apply,cfRealActualRowPerm_read31,id_eq] using e

#print axioms cfRealActualRowPerm_read31
#print axioms cfRealActualMatrix_diag31
#print axioms cfRealActualProductRestriction31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace.Local
