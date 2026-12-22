import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoWholeParent31
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Linarith

/-! Reconstruct the four literal slots of the same whole moment-one
factor from its three recorded scalars. This is closed-chamber
coordinate injectivity, not a positivity or topology assertion. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open private cf31COneTwoParent_sum31
  from HigherReconstruction.DiagonalSection31CFOriginalCOneTwoWholeParent31

theorem cf31COneTwoParent_readSlots31 (w : CF31ARRTWEllipsoidProduct31 0 2)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 0 2) :
    let X := cf31COneTwoParentX31 w
    let H := cf31COneTwoParentH31 w
    let D := cf31COneTwoParentD31 w
    cf31COneTwoParentAt31 w cf31COneTwoUpper31 = (X/2,H) ∧
    cf31COneTwoParentAt31 w cf31COneTwoLower31 = (X/2,-H) ∧
    cf31COneTwoParentAt31 w (cf31COneTwoGround31 0) = (-X/2-D/2,0) ∧
    cf31COneTwoParentAt31 w (cf31COneTwoGround31 1) = (-X/2+D/2,0) := by
  intro X H D
  let B := cf31ARRTWWholeRetained31 0 2
  let a := (cf31COneTwoParentAt31 w cf31COneTwoUpper31).1
  let g₀ := (cf31COneTwoParentAt31 w (cf31COneTwoGround31 0)).1
  let g₁ := (cf31COneTwoParentAt31 w (cf31COneTwoGround31 1)).1
  obtain ⟨hc,hg₀,hg₁,_,_⟩ := cf31COneTwoParentAt_chamber31 w hw
  have hsum := (cf31COneTwoParent_sum31 w Prod.fst).symm.trans (w B).property.1
  rw [hc] at hsum
  change a+(a+(g₀+g₁))=0 at hsum
  have ha : a = X/2 := by
    change a = (a-(g₀+g₁)/2)/2
    linarith only [hsum]
  have h₀ : g₀ = -X/2-D/2 := by
    change g₀ = -(a-(g₀+g₁)/2)/2-(g₁-g₀)/2
    linarith only [hsum]
  have h₁ : g₁ = -X/2+D/2 := by
    change g₁ = -(a-(g₀+g₁)/2)/2+(g₁-g₀)/2
    linarith only [hsum]
  have hp : cf31COneTwoParentAt31 w cf31COneTwoUpper31 = (X/2,H) := Prod.ext ha rfl
  exact ⟨hp,hc.trans (congrArg bar hp),Prod.ext h₀ hg₀,Prod.ext h₁ hg₁⟩

theorem cf31COneTwoParent_factorEqOfScalar31 (w z : CF31ARRTWEllipsoidProduct31 0 2)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 0 2)
    (hz : z ∈ cf31ARRTWOpenEllipsoidClosure31 0 2)
    (hX : cf31COneTwoParentX31 w = cf31COneTwoParentX31 z)
    (hH : cf31COneTwoParentH31 w = cf31COneTwoParentH31 z)
    (hD : cf31COneTwoParentD31 w = cf31COneTwoParentD31 z) :
    w (cf31ARRTWWholeRetained31 0 2) = z (cf31ARRTWWholeRetained31 0 2) := by
  obtain ⟨wN,wS,w₀,w₁⟩ := cf31COneTwoParent_readSlots31 w hw
  obtain ⟨zN,zS,z₀,z₁⟩ := cf31COneTwoParent_readSlots31 z hz
  have read (i : CFDoubleLabels31 0 2) : cf31COneTwoParentAt31 w i = cf31COneTwoParentAt31 z i := by
    rcases i with e | (e | j)
    · have he : e = 0 := Fin.ext (by omega)
      subst e
      change cf31COneTwoParentAt31 w cf31COneTwoUpper31 = cf31COneTwoParentAt31 z cf31COneTwoUpper31
      rw [wN,zN,hX,hH]
    · have he : e = 0 := Fin.ext (by omega)
      subst e
      change cf31COneTwoParentAt31 w cf31COneTwoLower31 = cf31COneTwoParentAt31 z cf31COneTwoLower31
      rw [wS,zS,hX,hH]
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · change cf31COneTwoParentAt31 w (cf31COneTwoGround31 0) =
          cf31COneTwoParentAt31 z (cf31COneTwoGround31 0)
        rw [w₀,z₀,hX,hD]
      · change cf31COneTwoParentAt31 w (cf31COneTwoGround31 1) =
          cf31COneTwoParentAt31 z (cf31COneTwoGround31 1)
        rw [w₁,z₁,hX,hD]
  apply Subtype.ext
  funext i
  exact read i.val

#print axioms cf31COneTwoParent_readSlots31
#print axioms cf31COneTwoParent_factorEqOfScalar31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
