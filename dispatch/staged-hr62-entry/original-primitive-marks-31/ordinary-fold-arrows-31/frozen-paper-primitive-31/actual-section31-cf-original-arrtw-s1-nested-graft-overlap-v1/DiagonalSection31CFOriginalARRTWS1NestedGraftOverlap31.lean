import HigherReconstruction.DiagonalSection31CFOriginalARRTWActiveGraftRadius31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWS1GraftNormalize31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWS1ConjugateGraft31
import Mathlib.Tactic.Ring

/-! The specific overlap where the same S₁ pair persists in a deeper
published chart. Contract only its *positive* intervening ancestors.
The retained normal may be zero, and all other corner parameters
remain unaltered. Positions are read in the same chart, not equated
just because two compactifications have the same open chamber. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

/-- Apply the actual overlap collapse to the same ordered two leaf
evaluations, rather than matching unordered factor values. -/
theorem cf31ARRTWS1ChildGraft_mergeAncestors31
    (P : List CF31MagnifyingStep) (ζ v : ℝ × ℝ) (r : ℝ) (i : Bool) :
    cf31GraftPath P (cf31ARRTWS1ChildGraft31 ζ v r i) =
      cf31ARRTWS1ChildGraft31 (cf31GraftPath P ζ) v (cf31GraftScale P*r) i := by
  calc
    _ = cf31GraftPath P
        (cf31GraftPath [(ζ,r)] (cf31ARRTWS1ChildVector31 v i)) := rfl
    _ = cf31GraftPath (P ++ [(ζ,r)]) (cf31ARRTWS1ChildVector31 v i) :=
      (cf31GraftPath_append31 P [(ζ,r)] (cf31ARRTWS1ChildVector31 v i)).symm
    _ = cf31GraftPath [cf31GraftMergedChild31 P (ζ,r)] (cf31ARRTWS1ChildVector31 v i) :=
      cf31GraftMergedChild_read31 P [] (ζ,r) (cf31ARRTWS1ChildVector31 v i)
    _ = _ := rfl

/-- Source height and the first-aerial normal are read *after* the same
positive ancestor merge. No inverse of the retained r is used. -/
theorem cf31ARRTWS1MergedFirstAerial_read31
    (P : List CF31MagnifyingStep) (ζ v : ℝ × ℝ) (r : ℝ)
    (hP : ∀ a ∈ P, 0 < a.2)
    (hh : 0 < (cf31GraftPath P (cf31ARRTWS1ChildGraft31 ζ v r false)).2) :
    let p := cf31GraftPath P (cf31ARRTWS1ChildGraft31 ζ v r false)
    let q := cf31GraftPath P (cf31ARRTWS1ChildGraft31 ζ v r true)
    let s := cf31GraftScale P
    let ρ := Real.sqrt 2 * (s*r) / p.2
    let u := Real.sqrt 2 • v
    cf31ARRTWS1NormalizePoint31 p q = (ρ*u.1,1+ρ*u.2) ∧
      (ρ = 0 ↔ r = 0) := by
  intro p q s ρ u
  let a := cf31GraftPath P ζ
  have hp : p = a - (s*r) • v := by
    change cf31GraftPath P (cf31ARRTWS1ChildGraft31 ζ v r false) = _
    rw [cf31ARRTWS1ChildGraft_mergeAncestors31]
    change a + (s*r) • (-v) = _
    exact (congrArg (fun t : ℝ × ℝ => a+t) (smul_neg (s*r) v)).trans
      (sub_eq_add_neg a ((s*r) • v)).symm
  have hq : q = a + (s*r) • v := by
    exact cf31ARRTWS1ChildGraft_mergeAncestors31 P ζ v r true
  have ha : 0 < (a - (s*r) • v).2 := by
    have ht : 0 < p.2 := hh
    rw [hp] at ht
    exact ht
  have hn := (cf31ARRTWS1_graftToFirstAerial31 a v (s*r) ha).2
  constructor
  · have hm : ρ = Real.sqrt 2 * (s*r) / (a - (s*r) • v).2 := by
      change Real.sqrt 2 * (s*r) / p.2 = _
      rw [hp]
    rw [hp,hq,hm]
    exact hn
  · have hs : 0 < s := cf31GraftScale_pos31 P hP
    have hrt : 0 < Real.sqrt (2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hp0 : 0 < p.2 := hh
    have e : ρ = (Real.sqrt 2 * s / p.2)*r := by
      change Real.sqrt 2 * (s*r) / p.2 = (Real.sqrt 2 * s / p.2)*r
      ring
    rw [e]
    exact ⟨fun hr => (mul_eq_zero.mp hr).resolve_left
        (div_pos (mul_pos hrt hs) hp0).ne',
      fun hr => by rw [hr, mul_zero]⟩

#print axioms cf31ARRTWS1ChildGraft_mergeAncestors31
#print axioms cf31ARRTWS1MergedFirstAerial_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
