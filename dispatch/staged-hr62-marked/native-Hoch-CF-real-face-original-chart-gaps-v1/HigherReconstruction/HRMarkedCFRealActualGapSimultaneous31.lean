import HigherReconstruction.HRMarkedCFRealActualFactorAdmissibility31
import HigherReconstruction.HRMarkedCFSmallPositiveFinite31

/-! A common positive gluing scale keeps every actual inner aerial
below every outer aerial, and every shifted inner ground between
the original outer grounds preceding and following the merged mark. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {a m u n : ℕ} (S : Factor a m) (T : Factor u n)
  (x : S.X (K:=K)) (y : T.X (K:=K))
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 145000

def cfRealActualRawGaps31 (q : Fin n) (t : K) : Prop :=
  (∀ (i : Fin a) (j : Fin u),
    t*(cfRealFactorPoint31 S x (.inl i)).2 < (cfRealFactorPoint31 T y (.inl j)).2) ∧
  (∀ (i : Fin m) (j : Fin n), j < q →
    (cfRealFactorPoint31 T y (.inr j)).1 <
      (cfRealFactorPoint31 T y (.inr q)).1+t*(cfRealFactorPoint31 S x (.inr i)).1) ∧
  (∀ (i : Fin m) (j : Fin n), q < j →
    (cfRealFactorPoint31 T y (.inr q)).1+t*(cfRealFactorPoint31 S x (.inr i)).1 <
      (cfRealFactorPoint31 T y (.inr j)).1)

theorem cfRealActualRawGaps_small31 (q : Fin n) :
    ∃ δ : K, 0 < δ ∧ ∀ t, 0 < t → t < δ → cfRealActualRawGaps31 S T x y q t := by
  obtain ⟨p,hp,air⟩ := cfFinitePositiveAffineScales31
    (fun ij : Fin a × Fin u => (cfRealFactorPoint31 T y (.inl ij.2)).2)
    (fun ij => -(cfRealFactorPoint31 S x (.inl ij.1)).2)
    (fun ij => cfRealActualFactorAirPositive31 T y ij.2)
  obtain ⟨c,hc,left⟩ := cfFinitePositiveAffineScales31
    (fun ij : Fin m × {j : Fin n // j < q} =>
      (cfRealFactorPoint31 T y (.inr q)).1 - (cfRealFactorPoint31 T y (.inr ij.2.val)).1)
    (fun ij => (cfRealFactorPoint31 S x (.inr ij.1)).1)
    (fun ij => sub_pos.mpr (cfRealActualFactorGroundIncreasing31 T y ij.2.property))
  obtain ⟨d,hd,right⟩ := cfFinitePositiveAffineScales31
    (fun ij : Fin m × {j : Fin n // q < j} =>
      (cfRealFactorPoint31 T y (.inr ij.2.val)).1 - (cfRealFactorPoint31 T y (.inr q)).1)
    (fun ij => -(cfRealFactorPoint31 S x (.inr ij.1)).1)
    (fun ij => sub_pos.mpr (cfRealActualFactorGroundIncreasing31 T y ij.2.property))
  refine ⟨min p (min c d),lt_min hp (lt_min hc hd),?_⟩
  intro t ht hlt
  have near : t < min c d := lt_of_lt_of_le hlt (min_le_right _ _)
  refine ⟨?_,?_,?_⟩
  · intro i j
    have h := air t ht (lt_of_lt_of_le hlt (min_le_left _ _)) (i,j)
    simp only [mul_neg] at h
    linarith only [h]
  · intro i j hj
    have h := left t ht (lt_of_lt_of_le near (min_le_left _ _)) (i,⟨j,hj⟩)
    linarith only [h]
  · intro i j hj
    have h := right t ht (lt_of_lt_of_le near (min_le_right _ _)) (i,⟨j,hj⟩)
    simp only [mul_neg] at h
    linarith only [h]

#print axioms cfRealActualRawGaps_small31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
