import HigherReconstruction.DiagonalSection31CFOriginalA5S1AerialPairCoordinates31
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Actual overlap for the ARRTW Type-I pair (original first aerial
and moving aerial). Normalize the distinguished child, not the cluster
center. Its height h remains positive at the zero radius, so this
transition never divides by the disappearing cluster radius. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31ARRTWS1NormalizePoint31 (a p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 - a.1)/a.2, p.2/a.2)

/-- The direct ordered pair in the published graft, center ζ and
moment-one child positions -v and v. No hypothesis on ρ is needed to
compare the coordinates; they still agree at ρ=0. -/
theorem cf31ARRTWS1_graftToFirstAerial31
    (ζ v : ℝ × ℝ) (r : ℝ) (h : 0 < (ζ - r • v).2) :
    let p := ζ - r • v
    let q := ζ + r • v
    let ρ := Real.sqrt 2 * r / p.2
    let u := Real.sqrt 2 • v
    cf31ARRTWS1NormalizePoint31 p p = (0,1) ∧
      cf31ARRTWS1NormalizePoint31 p q = (ρ*u.1,1+ρ*u.2) := by
  intro p q ρ u
  have h₂ : (Real.sqrt (2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have hh : Real.sqrt (2:ℝ) * Real.sqrt (2:ℝ) = 2 :=
    (pow_two _).symm.trans h₂
  change 0 < ζ.2 - r * v.2 at h
  have hne := h.ne'
  constructor
  · apply Prod.ext
    · change (p.1 - p.1)/p.2 = 0
      rw [sub_self,zero_div]
    · change (ζ.2 - r * v.2)/(ζ.2 - r * v.2) = 1
      exact div_self hne
  · apply Prod.ext
    · change ((ζ.1 + r*v.1) - (ζ.1 - r*v.1))/(ζ.2 - r*v.2) =
        (Real.sqrt 2 * r / (ζ.2 - r*v.2)) * (Real.sqrt 2 * v.1)
      calc
        _ = (2*r*v.1)/(ζ.2 - r*v.2) := by
          apply congrArg (fun a : ℝ => a / (ζ.2-r*v.2))
          ring
        _ = _ := by
          apply (div_eq_iff hne).2
          calc
            (2*r*v.1) = (Real.sqrt 2 * Real.sqrt 2)*r*v.1 :=
              congrArg (fun t : ℝ => t*r*v.1) hh.symm
            _ = (Real.sqrt 2 * r) * (Real.sqrt 2 * v.1) := by ring
            _ = ((Real.sqrt 2 * r / (ζ.2-r*v.2)) * (ζ.2-r*v.2)) *
                (Real.sqrt 2 * v.1) := by rw [div_mul_cancel₀ _ hne]
            _ = _ := mul_right_comm _ _ _
    · change (ζ.2 + r*v.2)/(ζ.2 - r*v.2) =
        1 + (Real.sqrt 2 * r / (ζ.2-r*v.2)) * (Real.sqrt 2 * v.2)
      calc
        _ = ((ζ.2 - r*v.2) + 2*r*v.2)/(ζ.2-r*v.2) := by
          apply congrArg (fun a : ℝ => a / (ζ.2-r*v.2))
          ring
        _ = 1 + (2*r*v.2)/(ζ.2-r*v.2) := by rw [add_div, div_self hne]
        _ = _ := by
          have e : (2*r*v.2)/(ζ.2-r*v.2) =
              (Real.sqrt 2 * r / (ζ.2-r*v.2)) * (Real.sqrt 2 * v.2) := by
            apply (div_eq_iff hne).2
            calc
              (2*r*v.2) = (Real.sqrt 2 * Real.sqrt 2)*r*v.2 :=
                congrArg (fun t : ℝ => t*r*v.2) hh.symm
              _ = (Real.sqrt 2 * r) * (Real.sqrt 2 * v.2) := by ring
              _ = ((Real.sqrt 2 * r / (ζ.2-r*v.2)) * (ζ.2-r*v.2)) *
                  (Real.sqrt 2 * v.2) := by rw [div_mul_cancel₀ _ hne]
              _ = _ := mul_right_comm _ _ _
          rw [e]

/-- Applied to the actual retained outer slots, the same graft read gives
exactly the native blow-down chart, with its original ground order and
its fixed moving label, for the very same radius and direction. -/
theorem cf31ARRTWS1_graftMovingChart31 {b n : ℕ} (x : Chart ℝ b n)
    (ζ v : ℝ × ℝ) (r : ℝ) (h : 0 < (ζ - r • v).2) :
    let p := ζ - r • v
    let q := ζ + r • v
    let ρ := Real.sqrt 2 * r / p.2
    let u := Real.sqrt 2 • v
    aerial (cf31A5S1PairChart x ρ u) (cf31A5S1PairMoving b) =
      cf31ARRTWS1NormalizePoint31 p q ∧
      cf31A5S1PairForget (cf31A5S1PairChart x ρ u) = x := by
  intro p q ρ u
  exact ⟨(cf31ARRTWS1_graftToFirstAerial31 ζ v r h).2.symm,
    cf31A5S1PairForget_chart31 x ρ u⟩

#print axioms cf31ARRTWS1_graftToFirstAerial31
#print axioms cf31ARRTWS1_graftMovingChart31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
