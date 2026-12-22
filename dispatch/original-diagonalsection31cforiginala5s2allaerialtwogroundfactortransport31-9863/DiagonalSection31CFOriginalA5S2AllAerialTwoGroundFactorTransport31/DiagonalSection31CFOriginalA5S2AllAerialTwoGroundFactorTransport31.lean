import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialVariableOuterEscapingGapSmooth31
import HigherReconstruction.DiagonalSection31CFOriginalA5FactorVolumeFubini31
import Mathlib.MeasureTheory.Measure.Dirac

/-! The original zero-aerial outer factor of the dimension-matched
all-aerial real face is the two-ground point. Its positive real-affine
normalization is exactly the original ordered rank tuple, not
ambient Lebesgue measure on a lower-dimensional slice. The actual
factor measure is transported, with mass one, to that very tuple. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration MeasureTheory
attribute [local instance] cf31OriginalFactorMeasurableSpace31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)

/-- Same integer-rank section used by the original variable-outer insertion. -/
def cf31A5OriginalTwoGroundRankSites31 : CF31A5VariableOuterSites31 F :=
  fun i => (i.val : ℝ)

theorem cf31A5OriginalTwoGroundRankSites_strict31 :
    StrictMono (cf31A5OriginalTwoGroundRankSites31 F) := by
  intro i j h
  exact Nat.cast_lt.mpr (show i.val < j.val from h)

theorem cf31A5OriginalTwoGroundRankSites_normalize31
    (hTwo : m-F.grounds.card+1 = 2) (y : CF31A5VariableOuterSites31 F) (hy : StrictMono y) :
    let i₀ := Fin.cast hTwo.symm (0 : Fin 2)
    let i₁ := Fin.cast hTwo.symm (1 : Fin 2)
    let s := y i₁-y i₀
    0 < s ∧ (∀ i, (y i-y i₀)/s = cf31A5OriginalTwoGroundRankSites31 F i) := by
  intro i₀ i₁ s
  have h01 : i₀ < i₁ := by
    change (0:ℕ) < 1
    exact Nat.zero_lt_succ 0
  have hs : 0 < s := sub_pos.mpr (hy h01)
  refine ⟨hs,?_⟩
  intro i
  have hi : i.val = 0 ∨ i.val = 1 := by
    have hb : i.val < 2 := lt_of_lt_of_le i.isLt hTwo.le
    omega
  rcases hi with h | h
  · have e : i = i₀ := Fin.ext h
    have h₀ : cf31A5OriginalTwoGroundRankSites31 F i = (0:ℝ) := by
      change (i.val : ℝ) = 0
      rw [h,Nat.cast_zero]
    rw [h₀,e,sub_self,zero_div]
  · have e : i = i₁ := Fin.ext h
    have h₁ : cf31A5OriginalTwoGroundRankSites31 F i = (1:ℝ) := by
      change (i.val : ℝ) = 1
      rw [h,Nat.cast_one]
    rw [h₁,e]
    change s/s = (1:ℝ)
    exact div_self hs.ne'

/-- The constant representative has source the original two-ground factor. -/
def cf31A5OriginalTwoGroundFactorToSites31 :
    Factor.ground.X (K:=ℝ) → CF31A5VariableOuterSites31 F :=
  fun _ => cf31A5OriginalTwoGroundRankSites31 F

theorem cf31A5OriginalTwoGroundFactorVolume_map31 :
    (cf31OriginalFactorVolume31 Factor.ground).map (cf31A5OriginalTwoGroundFactorToSites31 F) =
      Measure.dirac (cf31A5OriginalTwoGroundRankSites31 F) := by
  change (Measure.dirac (PUnit.unit : Factor.ground.X (K:=ℝ))).map
    (cf31A5OriginalTwoGroundFactorToSites31 F) = _
  exact Measure.map_dirac measurable_const _

theorem cf31A5OriginalTwoGroundFactorVolume_integral31
    (f : CF31A5VariableOuterSites31 F → ℝ) :
    (∫ y, f y ∂((cf31OriginalFactorVolume31 Factor.ground).map
      (cf31A5OriginalTwoGroundFactorToSites31 F))) =
      Factor.ground.integral actualRealAnalytic31
        (fun p => f (cf31A5OriginalTwoGroundFactorToSites31 F p)) := by
  rw [cf31A5OriginalTwoGroundFactorVolume_map31]
  exact integral_dirac f (cf31A5OriginalTwoGroundRankSites31 F)

#print axioms cf31A5OriginalTwoGroundRankSites_strict31
#print axioms cf31A5OriginalTwoGroundRankSites_normalize31
#print axioms cf31A5OriginalTwoGroundFactorVolume_map31
#print axioms cf31A5OriginalTwoGroundFactorVolume_integral31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
