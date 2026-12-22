import HigherReconstruction.DiagonalSection31CFOriginalDoubledOpenReads31
import HigherReconstruction.DiagonalSection31CFOriginalA8AffineOpenSmoothInverse31
import HigherReconstruction.DiagonalSection31CFOriginalPrintPhaseInteriorSmooth31
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Batteries.Tactic.OpenPrivate

/-! The centered ARRTW §3.5 slice in the original *open* affine coordinates.
The ambient formula puts the two exact native first-aerial points at
`(0,1),(0,-1)` before centering, so its square moment is positive without
a collision hypothesis. Its left inverse is the already verified first-
aerial reading, not any claim about an ambient right inverse away from
the centered slice. There are no corner or orientation assumptions. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped BigOperators
open private cf31Aerial_contDiff cf31Bar_contDiff
  from HigherReconstruction.DiagonalSection31CFOriginalPrintPhaseInteriorSmooth31
variable {b n : ℕ}

def cf31ARRTWAmbientDoubledPoint (x : Chart ℝ b n) : CFDoubleLabels31 b n → ℝ × ℝ
  | .inl i => aerial x i
  | .inr (.inl i) => bar (aerial x i)
  | .inr (.inr j) => (x (.inr j), 0)

def cf31ARRTWAmbientMean (x : Chart ℝ b n) : ℝ :=
  (∑ p : CFDoubleLabels31 b n, (cf31ARRTWAmbientDoubledPoint x p).1) /
    (Fintype.card (CFDoubleLabels31 b n) : ℝ)

def cf31ARRTWAmbientSqMoment (x : Chart ℝ b n) : ℝ :=
  ∑ p : CFDoubleLabels31 b n, (((cf31ARRTWAmbientDoubledPoint x p).1 - cf31ARRTWAmbientMean x)^2 +
    (cf31ARRTWAmbientDoubledPoint x p).2^2)

theorem cf31ARRTWAmbientSqMoment_pos31 (x : Chart ℝ b n) :
    0 < cf31ARRTWAmbientSqMoment x := by
  let p : CFDoubleLabels31 b n := .inl (0 : Fin (b+1))
  let a : CFDoubleLabels31 b n → ℝ := fun i =>
    ((cf31ARRTWAmbientDoubledPoint x i).1 - cf31ARRTWAmbientMean x)^2 +
      (cf31ARRTWAmbientDoubledPoint x i).2^2
  have hp : 0 < a p := by
    change 0 < ((0 : ℝ) - cf31ARRTWAmbientMean x)^2 + (1 : ℝ)^2
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos zero_lt_one _)
  change 0 < ∑ i, a i
  exact hp.trans_le (Finset.single_le_sum (s := Finset.univ) (f := a)
    (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ p))

def cf31ARRTWAmbientScale (x : Chart ℝ b n) : ℝ :=
  (Real.sqrt (cf31ARRTWAmbientSqMoment x))⁻¹

theorem cf31ARRTWAmbientScale_pos31 (x : Chart ℝ b n) : 0 < cf31ARRTWAmbientScale x :=
  inv_pos.mpr (Real.sqrt_pos.mpr (cf31ARRTWAmbientSqMoment_pos31 x))

def cf31ARRTWAmbientInput (x : Chart ℝ b n) : CF31A8AffineFrame b n
  | .inl false => -(cf31ARRTWAmbientScale x * cf31ARRTWAmbientMean x)
  | .inl true => cf31ARRTWAmbientScale x
  | .inr i => x i

def cf31ARRTWAmbientSection (x : Chart ℝ b n) : CF31A8AffineFrame b n :=
  cf31A8RestoreAffineCoordinates (cf31ARRTWAmbientInput x)

def cf31ARRTWAmbientFirstRead (z : CF31A8AffineFrame b n) : Chart ℝ b n :=
  fun i => cf31A8ReadAffineCoordinates z (.inr i)

private theorem cf31ARRTWAmbientDoubledPoint_contDiff31 (p : CFDoubleLabels31 b n) :
    ContDiff ℝ ⊤ (fun x : Chart ℝ b n => cf31ARRTWAmbientDoubledPoint x p) := by
  rcases p with i | p
  · exact cf31Aerial_contDiff i
  · rcases p with i | j
    · exact cf31Bar_contDiff.comp (cf31Aerial_contDiff i)
    · exact (contDiff_apply ℝ ℝ (.inr j : Slot b n)).prodMk contDiff_const

private theorem cf31ARRTWAmbientMean_contDiff31 :
    ContDiff ℝ ⊤ (cf31ARRTWAmbientMean (b:=b) (n:=n)) := by
  have h : ContDiff ℝ ⊤ (fun x : Chart ℝ b n =>
      ∑ p : CFDoubleLabels31 b n, (cf31ARRTWAmbientDoubledPoint x p).1) :=
    ContDiff.sum fun p _ => contDiff_fst.comp (cf31ARRTWAmbientDoubledPoint_contDiff31 p)
  exact h.div_const _

private theorem cf31ARRTWAmbientSqMoment_contDiff31 :
    ContDiff ℝ ⊤ (cf31ARRTWAmbientSqMoment (b:=b) (n:=n)) := by
  apply ContDiff.sum
  intro p _
  have h := cf31ARRTWAmbientDoubledPoint_contDiff31 p
  exact (((contDiff_fst.comp h).sub cf31ARRTWAmbientMean_contDiff31).pow 2).add
    ((contDiff_snd.comp h).pow 2)

private theorem cf31ARRTWAmbientScale_contDiff31 :
    ContDiff ℝ ⊤ (cf31ARRTWAmbientScale (b:=b) (n:=n)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have h : ContDiffAt ℝ ⊤ (fun y : Chart ℝ b n => Real.sqrt (cf31ARRTWAmbientSqMoment y)) x :=
    cf31ARRTWAmbientSqMoment_contDiff31.contDiffAt.sqrt (cf31ARRTWAmbientSqMoment_pos31 x).ne'
  exact h.inv (Real.sqrt_pos.mpr (cf31ARRTWAmbientSqMoment_pos31 x)).ne'

theorem cf31ARRTWAmbientSection_contDiff31 :
    ContDiff ℝ ⊤ (cf31ARRTWAmbientSection (b:=b) (n:=n)) := by
  have h : ContDiff ℝ ⊤ (cf31ARRTWAmbientInput (b:=b) (n:=n)) := by
    apply contDiff_pi.2
    rintro (q | i)
    · cases q
      · exact (cf31ARRTWAmbientScale_contDiff31.mul cf31ARRTWAmbientMean_contDiff31).neg
      · exact cf31ARRTWAmbientScale_contDiff31
    · exact contDiff_apply ℝ ℝ i
  exact cf31A8RestoreAffine_contDiff31.comp h

theorem cf31ARRTWAmbientFirstRead_contDiffAt31 (z : CF31A8AffineFrame b n)
    (hz : 0 < z (.inl true)) : ContDiffAt ℝ ⊤ cf31ARRTWAmbientFirstRead z := by
  apply contDiffAt_pi.2
  intro i
  exact (contDiff_apply ℝ ℝ (.inr i : Sum Bool (Slot b n))).contDiffAt.comp z
    (cf31A8ReadAffine_contDiffAt31 z hz)

theorem cf31ARRTWAmbientSection_firstHeight31 (x : Chart ℝ b n) :
    0 < cf31ARRTWAmbientSection x (.inl true) := cf31ARRTWAmbientScale_pos31 x

theorem cf31ARRTWAmbientFirstRead_leftInverse31 (x : Chart ℝ b n) :
    cf31ARRTWAmbientFirstRead (cf31ARRTWAmbientSection x) = x := by
  let s := cf31ARRTWAmbientScale x
  let a := cf31ARRTWAmbientMean x
  have hs : s ≠ 0 := (cf31ARRTWAmbientScale_pos31 x).ne'
  funext i
  rcases i with ⟨i,t⟩ | j
  · cases t
    · change ((1 : ℝ)*(-(s*a)) + s*x (.inl (i,false)) - (-(s*a))) / s = x (.inl (i,false))
      exact (div_eq_iff hs).2 (by ring)
    · change ((0 : ℝ)*(-(s*a)) + s*x (.inl (i,true))) / s = x (.inl (i,true))
      exact (div_eq_iff hs).2 (by ring)
  · change ((1 : ℝ)*(-(s*a)) + s*x (.inr j) - (-(s*a))) / s = x (.inr j)
    exact (div_eq_iff hs).2 (by ring)

#print axioms cf31ARRTWAmbientSqMoment_pos31
#print axioms cf31ARRTWAmbientScale_pos31
#print axioms cf31ARRTWAmbientSection_contDiff31
#print axioms cf31ARRTWAmbientFirstRead_contDiffAt31
#print axioms cf31ARRTWAmbientSection_firstHeight31
#print axioms cf31ARRTWAmbientFirstRead_leftInverse31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
