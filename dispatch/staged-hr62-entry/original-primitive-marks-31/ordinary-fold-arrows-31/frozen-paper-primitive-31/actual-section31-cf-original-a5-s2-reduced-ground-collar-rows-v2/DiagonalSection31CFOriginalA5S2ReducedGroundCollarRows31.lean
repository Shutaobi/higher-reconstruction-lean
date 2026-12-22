import HigherReconstruction.DiagonalSection31CFOriginalA5S2ReducedGroundCollar31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedGapOpen31
import Mathlib.Tactic.NormNum

/-! Literal reduced open collar coordinates: one upper point at the
original merged rank and positive height, the retained ground at its
opposite rank. Their order inequalities in the old file are vacuous
only for the empty inner ground set, never for an escaping arc. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical

def cf31A5ReducedGroundCollarInput31 (l : Fin 2) (r : ℝ) :
    cf31A5OriginalUnqualifiedGapOpen31 (cf31A5ReducedGroundFace31 l) := by
  let F := cf31A5ReducedGroundFace31 l
  let x := cf31A5ReducedGroundInnerChart31 l
  have e : F.grounds.card = 0 := Finset.card_empty
  refine ⟨(x.val,r),x.property,?_⟩
  change cf31A5OriginalUnqualifiedCrossGaps31 F (x.val,r)
  constructor
  · intro i
    exact Fin.elim0 (Fin.cast e i)
  · intro i
    exact Fin.elim0 (Fin.cast e i)

def cf31A5ReducedGroundCollarInward31 (l : Fin 2) (r : ℝ) (hr : 0 < r) :
    CFConfPlus31 ℝ 0 1 :=
  cf31A5OriginalUnqualifiedInwardConfig31 (cf31A5ReducedGroundFace31 l)
    (cf31A5ReducedGroundFace_positive31 l) rfl (cf31A5ReducedGroundCollarInput31 l r) hr

theorem cf31A5ReducedGroundCollarAir31 (l : Fin 2) (r : ℝ) (hr : 0 < r)
    (i : Fin 1) :
    (cf31A5ReducedGroundCollarInward31 l r hr).air i = ((l.val : ℝ),r) := by
  let F := cf31A5ReducedGroundFace31 l
  let ha := cf31A5ReducedGroundFace_positive31 l
  let x := cf31A5ReducedGroundInnerChart31 l
  change cf31A5OriginalUnqualifiedParentPoint31 F ha rfl x.val r (.inl i) = _
  rw [cf31A5OriginalUnqualifiedParentAir_read31 F ha rfl x.val r i]
  have h0 : cf31A5OriginalUnqualifiedInnerAirIndex31 F ha rfl i = 0 := by
    apply Fin.ext
    let a : ℕ := (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha rfl i).val
    have hk : a < F.aerials.card - 1 + 1 :=
      (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha rfl i).isLt
    have hn : F.aerials.card = 1 := by
      change (Finset.univ : Finset (Fin 1)).card = 1
      simp
    have hbound : F.aerials.card - 1 + 1 = 1 := by omega
    have hk' : a < 1 := hk.trans_le (le_of_eq hbound)
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk')
  rw [h0]
  change (((cfRealExactGroundMark31 F).val : ℝ)+r*0,r*1) = ((l.val:ℝ),r)
  rw [show (cfRealExactGroundMark31 F).val = l.val from cf31A5ReducedGround_mergedRank31 l,
    mul_zero,add_zero,mul_one]

theorem cf31A5ReducedGroundCollarGround31 (l : Fin 2) (r : ℝ) (hr : 0 < r)
    (j : Fin 1) :
    (cf31A5ReducedGroundCollarInward31 l r hr).real j =
      (l.val : ℝ)+(-1:ℝ)^l.val := by
  let F := cf31A5ReducedGroundFace31 l
  let ha := cf31A5ReducedGroundFace_positive31 l
  let x := cf31A5ReducedGroundInnerChart31 l
  let q := cf31A5ReducedGroundOutside31 l
  have hj : j = q.val := Subsingleton.elim _ _
  change (cf31A5OriginalUnqualifiedParentPoint31 F ha rfl x.val r (.inr j)).1 = _
  rw [hj,cf31A5OriginalUnqualifiedOutsideGround31 F ha rfl x.val r q]
  change ((cfRealExactGroundOutside31 F q).val : ℝ) = (l.val : ℝ)+(-1:ℝ)^l.val
  have e := cf31A5OriginalTwoGround_signedGap31 F (cf31A5ReducedGroundFace_two31 l) q
  change ((cfRealExactGroundOutside31 F q).val : ℝ) -
    ((cfRealExactGroundMark31 (cf31A5ReducedGroundFace31 l)).val : ℝ) = (-1:ℝ)^l.val at e
  rw [cf31A5ReducedGround_mergedRank31] at e
  exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)

#print axioms cf31A5ReducedGroundCollarInput31
#print axioms cf31A5ReducedGroundCollarAir31
#print axioms cf31A5ReducedGroundCollarGround31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
