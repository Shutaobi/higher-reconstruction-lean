import HigherReconstruction.DiagonalSection31CFOriginalDoubledOpenReads31
import HigherReconstruction.DiagonalSection31CFOriginalOrbitHarmonicPhase31
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! The real centering/unit-square-moment section of Alekseev–Rossi–
Torossian–Willwacher §3.5 on the **same** labelled ordered open
configurations. The section moves only by a positive real affine map,
so the actual `cfNormalizeAffine31` chart and every original ordered
phase are unchanged. There is no statement about a compactification,
an orientation determinant, or an identification of boundary charts. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped BigOperators
variable {b m : ℕ}

def cf31ARRTWOpenMean (U : CFConfPlus31 ℝ b m) : ℝ :=
  (∑ p : CFDoubleLabels31 b m, (cf31DoubleOpenPoint U p).1) /
    (Fintype.card (CFDoubleLabels31 b m) : ℝ)

def cf31ARRTWOpenSqMoment (U : CFConfPlus31 ℝ b m) : ℝ :=
  ∑ p : CFDoubleLabels31 b m,
    (((cf31DoubleOpenPoint U p).1 - cf31ARRTWOpenMean U)^2 +
      (cf31DoubleOpenPoint U p).2^2)

theorem cf31ARRTWOpenSqMoment_pos31 (U : CFConfPlus31 ℝ b m) :
    0 < cf31ARRTWOpenSqMoment U := by
  let p : CFDoubleLabels31 b m := .inl (0 : Fin (b+1))
  let a : CFDoubleLabels31 b m → ℝ := fun i =>
    ((cf31DoubleOpenPoint U i).1 - cf31ARRTWOpenMean U)^2 + (cf31DoubleOpenPoint U i).2^2
  have hp : 0 < a p := by
    change 0 < ((U.air 0).1 - cf31ARRTWOpenMean U)^2 + (U.air 0).2^2
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (U.positive 0) _)
  change 0 < ∑ i, a i
  exact hp.trans_le (Finset.single_le_sum (s := Finset.univ) (f := a)
    (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ p))

def cf31ARRTWOpenScale (U : CFConfPlus31 ℝ b m) : ℝ :=
  (Real.sqrt (cf31ARRTWOpenSqMoment U))⁻¹

def cf31ARRTWOpenCentred (U : CFConfPlus31 ℝ b m) : CFConfPlus31 ℝ b m :=
  cfConfPositiveAffineAct31
    ⟨(-(cf31ARRTWOpenScale U * cf31ARRTWOpenMean U), cf31ARRTWOpenScale U),
      inv_pos.mpr (Real.sqrt_pos.mpr (cf31ARRTWOpenSqMoment_pos31 U))⟩ U

theorem cf31ARRTWOpenCentred_point31 (U : CFConfPlus31 ℝ b m) (p : CFDoubleLabels31 b m) :
    cf31DoubleOpenPoint (cf31ARRTWOpenCentred U) p =
      (cf31ARRTWOpenScale U * ((cf31DoubleOpenPoint U p).1 - cf31ARRTWOpenMean U),
        cf31ARRTWOpenScale U * (cf31DoubleOpenPoint U p).2) := by
  let s := cf31ARRTWOpenScale U
  let a := cf31ARRTWOpenMean U
  rcases p with i | p
  · apply Prod.ext
    · change -(s*a) + s*(U.air i).1 = s*((U.air i).1-a)
      ring
    · rfl
  · rcases p with i | j
    · apply Prod.ext
      · change -(s*a) + s*(U.air i).1 = s*((U.air i).1-a)
        ring
      · change -(s*(U.air i).2) = s*(-(U.air i).2)
        ring
    · apply Prod.ext
      · change -(s*a) + s*U.real j = s*(U.real j-a)
        ring
      · change (0:ℝ) = s*0
        exact (mul_zero s).symm

theorem cf31ARRTWOpenCentred_moments31 (U : CFConfPlus31 ℝ b m) :
    let Z := cf31DoubleOpenPoint (cf31ARRTWOpenCentred U)
    (∑ p, (Z p).1) = 0 ∧ (∑ p, (Z p).2) = 0 ∧
      (∑ p, ((Z p).1^2 + (Z p).2^2)) = 1 := by
  intro Z
  let J := CFDoubleLabels31 b m
  let x : J → ℝ := fun p => (cf31DoubleOpenPoint U p).1
  let y : J → ℝ := fun p => (cf31DoubleOpenPoint U p).2
  let a := cf31ARRTWOpenMean U
  let s := cf31ARRTWOpenScale U
  let N : ℝ := Fintype.card J
  letI : Nonempty J := ⟨.inl (0 : Fin (b+1))⟩
  have hn : N ≠ 0 := by
    have hc : 0 < Fintype.card J := Fintype.card_pos
    exact ne_of_gt (Nat.cast_pos.mpr hc)
  have hmean : N * a = ∑ p, x p := by
    change N * ((∑ p, x p) / N) = ∑ p, x p
    rw [mul_comm N ((∑ p, x p) / N)]
    exact div_mul_cancel₀ _ hn
  have him : (∑ p, y p) = 0 := by
    change (∑ p : CFDoubleLabels31 b m, (cf31DoubleOpenPoint U p).2) = 0
    simp only [Fintype.sum_sum_type]
    change (∑ i : Fin (b+1), (U.air i).2) +
      ((∑ i : Fin (b+1), -(U.air i).2) + (∑ _ : Fin m, (0:ℝ))) = 0
    rw [Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib, add_neg_cancel]
  have hcard : (∑ _p : J, a) = N*a := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hs : s^2 * cf31ARRTWOpenSqMoment U = 1 := by
    let L := Real.sqrt (cf31ARRTWOpenSqMoment U)
    have h₁ : L^2 = cf31ARRTWOpenSqMoment U :=
      Real.sq_sqrt (cf31ARRTWOpenSqMoment_pos31 U).le
    have h₂ : s*L = 1 := inv_mul_cancel₀ (ne_of_gt
      (Real.sqrt_pos.mpr (cf31ARRTWOpenSqMoment_pos31 U)))
    calc
      _ = s^2 * L^2 := congrArg (fun t : ℝ => s^2*t) h₁.symm
      _ = (s*L)^2 := (mul_pow _ _ _).symm
      _ = 1 := by rw [h₂, one_pow]
  have hr (p : J) : (Z p).1 = s * (x p - a) :=
    congrArg Prod.fst (cf31ARRTWOpenCentred_point31 U p)
  have hi (p : J) : (Z p).2 = s * y p :=
    congrArg Prod.snd (cf31ARRTWOpenCentred_point31 U p)
  refine ⟨?_, ?_, ?_⟩
  · calc
      (∑ p, (Z p).1) = ∑ p, s*(x p-a) := Finset.sum_congr rfl fun p _ => hr p
      _ = s*(∑ p, (x p-a)) := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [Finset.sum_sub_distrib, hcard, hmean, sub_self, mul_zero]
  · calc
      (∑ p, (Z p).2) = ∑ p, s*y p := Finset.sum_congr rfl fun p _ => hi p
      _ = s*(∑ p, y p) := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [him, mul_zero]
  · calc
      (∑ p, ((Z p).1^2 + (Z p).2^2)) = ∑ p, s^2*((x p-a)^2+(y p)^2) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [hr p, hi p]
        ring
      _ = s^2 * (∑ p, ((x p-a)^2+(y p)^2)) := (Finset.mul_sum _ _ _).symm
      _ = 1 := hs

theorem cf31ARRTWOpenCentred_normalize31 (U : CFConfPlus31 ℝ b m) :
    cfNormalizeAffine31 (cf31ARRTWOpenCentred U) = cfNormalizeAffine31 U := by
  unfold cf31ARRTWOpenCentred
  exact cfConfPositiveAffineNormalize_act31 _ U

theorem cf31ARRTWOpenCentred_phase31 (G : Graph b m) (e : Slot b m) (U : CFConfPlus31 ℝ b m) :
    cf31ConfEdgePhase G e (cf31ARRTWOpenCentred U) =
      cf31PrintedEdgePhase G (cfNormalizeAffine31 U).val e := by
  calc
    _ = cf31PrintedEdgePhase G (cfNormalizeAffine31 (cf31ARRTWOpenCentred U)).val e :=
      cf31ConfEdgePhase_normalized G e _
    _ = _ := by rw [cf31ARRTWOpenCentred_normalize31]

#print axioms cf31ARRTWOpenSqMoment_pos31
#print axioms cf31ARRTWOpenCentred_point31
#print axioms cf31ARRTWOpenCentred_moments31
#print axioms cf31ARRTWOpenCentred_normalize31
#print axioms cf31ARRTWOpenCentred_phase31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
