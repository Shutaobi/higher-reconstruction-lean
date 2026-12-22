import HigherReconstruction.HRMarkedCFRealFaceFactorAxes31

/-! Zero mixed blocks of the original surviving real CF boundary graph,
with its two ordered diagonal factors. Only the given genuine chart
column order is used; zero is a consequence of original separation. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace.Local
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
  (V : F.Local (K:=K))
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 140000


structure CFRealFaceActualColumns31 where
  axes : CFRealActualAxes31 F L h ≃ ↥G.arcs
  inner : ∀ i : (cfActualInnerFactor31 F L h).factor.Axis, V.column (axes (.inl i)) = true
  outer : ∀ i : (cfActualOutsideFactor31 F L h).factor.Axis, V.column (axes (.inr i)) = false

omit [LinearOrder K] in
theorem cfRealActualCrossInnerOuter31 (C : CFRealFaceActualColumns31 F L h V)
    (x : V.X) (i : (cfActualInnerFactor31 F L h).factor.Axis) (j : (cfActualOutsideFactor31 F L h).factor.Axis) :
    V.rows x ((cfRealActualAxes31 F L h) (.inl i)) (C.axes (.inr j)) = 0 := by
  apply V.separated
  have hi := cfRealActualAxis_inside31 F L h i
  simp [hi,C.outer j]

omit [LinearOrder K] in
theorem cfRealActualCrossOuterInner31 (C : CFRealFaceActualColumns31 F L h V)
    (x : V.X) (i : (cfActualOutsideFactor31 F L h).factor.Axis) (j : (cfActualInnerFactor31 F L h).factor.Axis) :
    V.rows x ((cfRealActualAxes31 F L h) (.inr i)) (C.axes (.inl j)) = 0 := by
  apply V.separated
  let a := ((cfRealActualAxes31 F L h) (.inr i)).val
  have hi : ¬ (a.1 ∈ F.aerials ∧ inside F.aerials F.grounds a.2) :=
    fun p => cfRealActualAxis_outside31 F L h i p.1
  change decide (a.1 ∈ F.aerials ∧ inside F.aerials F.grounds a.2) ≠ V.column (C.axes (.inl j))
  simp [hi,C.inner j]

#print axioms cfRealActualCrossInnerOuter31
#print axioms cfRealActualCrossOuterInner31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace.Local
