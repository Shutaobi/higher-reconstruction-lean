import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoParentPositiveTripleRead31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoWholeParent31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildScaleRead31
import Mathlib.Tactic.Linarith

/-! The defining radial identities of the actual three-factor graph,
including radius zero. They are not inferred from a generic substitute
collar. The two genuine child-center gaps on the same original closure
give both radial identities by subtracting the true child and whole
slots. The radius is then recovered from the native moment-one
constraint, never by division by a vanishing scale. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoTripleDirection31 (j : Fin 2) (w : CF31ARRTWEllipsoidProduct31 0 2) :
    ℝ × ℝ :=
  let z := w (cf31COneTwoTriple31 j)
  ((z.val (cf31COneTwoTripleUpper31 j)).1 - (z.val (cf31COneTwoTripleGround31 j)).1,
    (z.val (cf31COneTwoTripleUpper31 j)).2)

def cf31COneTwoActualTripleScale31 (j : Fin 2) (w : CF31ARRTWEllipsoidProduct31 0 2) :
    ℝ :=
  cf31ARRTWActualChildScale31 (cf31ARRTWWholeRetained31 0 2)
    (cf31COneTwoTriple31 j) (Finset.subset_univ _) w

private theorem cf31COneTwoTripleSlotDistinct31 (j : Fin 2) :
    let p := cf31COneTwoTripleUpper31 j
    let q := cf31COneTwoTripleLower31 j
    let g := cf31COneTwoTripleGround31 j
    p ≠ q ∧ p ≠ g ∧ q ≠ g := by
  intro p q g
  constructor
  · intro e
    have h := congrArg Subtype.val e
    change (.inl (0:Fin 1) : CFDoubleLabels31 0 2) = .inr (.inl 0) at h
    cases h
  constructor
  · intro e
    have h := congrArg Subtype.val e
    change (.inl (0:Fin 1) : CFDoubleLabels31 0 2) = .inr (.inr j) at h
    cases h
  · intro e
    have h := congrArg Subtype.val e
    change (.inr (.inl (0:Fin 1)) : CFDoubleLabels31 0 2) = .inr (.inr j) at h
    cases Sum.inr.inj h

private theorem cf31COneTwoTripleSlotSum31 (j : Fin 2)
    (f : ↥(cf31COneTwoTriple31 j).val → ℝ) :
    (∑ i, f i) = f (cf31COneTwoTripleUpper31 j) +
      (f (cf31COneTwoTripleLower31 j) + f (cf31COneTwoTripleGround31 j)) := by
  let p := cf31COneTwoTripleUpper31 j
  let q := cf31COneTwoTripleLower31 j
  let g := cf31COneTwoTripleGround31 j
  obtain ⟨hpq,hpg,hqg⟩ := cf31COneTwoTripleSlotDistinct31 j
  have hpg' : p ∉ ({q,g} : Finset (↥(cf31COneTwoTriple31 j).val)) := by
    simp only [Finset.mem_insert,Finset.mem_singleton, not_or]
    exact ⟨hpq,hpg⟩
  have hU : (Finset.univ : Finset (↥(cf31COneTwoTriple31 j).val)) = {p,q,g} := by
    ext k
    have h : k.val ∈ ({(.inl 0 : CFDoubleLabels31 0 2),.inr (.inl 0),.inr (.inr j)} :
        Finset (CFDoubleLabels31 0 2)) := k.property
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    rcases h with e | e | e
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Or.inl (Subtype.ext e))
    · exact Or.inr (Or.inr (Subtype.ext e))
  rw [hU,Finset.sum_insert hpg',Finset.sum_pair hqg]

theorem cf31COneTwoTripleDirection_moment31 (j : Fin 2) (w : CF31ARRTWEllipsoidProduct31 0 2)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 0 2) :
    let u := cf31COneTwoTripleDirection31 j w
    (2/3:ℝ)*u.1^2+2*u.2^2 = 1 := by
  intro u
  let z := w (cf31COneTwoTriple31 j)
  let N := cf31COneTwoTripleUpper31 j
  let S := cf31COneTwoTripleLower31 j
  let Q := cf31COneTwoTripleGround31 j
  let a := (z.val N).1
  let v := (z.val N).2
  let g := (z.val Q).1
  have es : z.val S = bar (z.val N) := cf31COneTwoTriple_lowerRead31 j w hw
  have eg : (z.val Q).2 = 0 := cf31COneTwoTriple_groundReal31 j w hw
  have hsum := (cf31COneTwoTripleSlotSum31 j (fun i => (z.val i).1)).symm.trans z.property.1
  have hsq := (cf31COneTwoTripleSlotSum31 j (fun i => (z.val i).1^2+(z.val i).2^2)).symm.trans z.property.2.2
  change (z.val N).1 + ((z.val S).1+(z.val Q).1) = 0 at hsum
  change (z.val N).1^2+(z.val N).2^2 +
    ((z.val S).1^2+(z.val S).2^2 + ((z.val Q).1^2+(z.val Q).2^2)) = 1 at hsq
  rw [es] at hsum
  rw [es,eg] at hsq
  change a+(a+g) = 0 at hsum
  change a^2+v^2+(a^2+(-v)^2+(g^2+0^2)) = 1 at hsq
  have e : g = -2*a := by linarith only [hsum]
  change (2/3:ℝ)*(a-g)^2+2*v^2 = 1
  rw [e] at hsq ⊢
  nlinarith only [hsq]

theorem cf31COneTwoClosedParent_groundDelta31 (j : Fin 2) (w : CF31ARRTWEllipsoidProduct31 0 2) :
    (cf31COneTwoParentAt31 w cf31COneTwoUpper31).1 -
        (cf31COneTwoParentAt31 w (cf31COneTwoGround31 j)).1 =
      cf31COneTwoParentDelta31 j (cf31COneTwoParentX31 w) (cf31COneTwoParentD31 w) := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · unfold cf31COneTwoParentDelta31 cf31COneTwoGroundSide31 cf31COneTwoParentX31 cf31COneTwoParentD31
    have e : ((0:Fin 2).val : ℝ) = 0 := by norm_num
    rw [e]
    ring
  · unfold cf31COneTwoParentDelta31 cf31COneTwoGroundSide31 cf31COneTwoParentX31 cf31COneTwoParentD31
    have e : ((1:Fin 2).val : ℝ) = 1 := by norm_num
    rw [e]
    ring

theorem cf31COneTwoActualTripleScale_read31 (j : Fin 2) (w : CF31ARRTWEllipsoidProduct31 0 2)
    (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 0 2) :
    let r := cf31COneTwoActualTripleScale31 j w
    let δ := cf31COneTwoParentDelta31 j (cf31COneTwoParentX31 w) (cf31COneTwoParentD31 w)
    let H := cf31COneTwoParentH31 w
    let u := cf31COneTwoTripleDirection31 j w
    δ = r*u.1 ∧ H = r*u.2 ∧ r = cf31COneTwoTripleRadius31 δ H := by
  intro r δ H u
  let B := cf31ARRTWWholeRetained31 0 2
  let T := cf31COneTwoTriple31 j
  let hTB : T.val ⊆ B.val := Finset.subset_univ _
  have he := cf31ARRTWActualChildGap_onClosure31 B T hTB
    (cf31COneTwoTripleUpper31 j) (cf31COneTwoTripleGround31 j) w hw
  have hd : δ = r*u.1 :=
    (cf31COneTwoClosedParent_groundDelta31 j w).symm.trans (congrArg Prod.fst he)
  have hh : H = r*u.2 := by
    have e : (cf31COneTwoParentAt31 w cf31COneTwoUpper31).2 -
        (cf31COneTwoParentAt31 w (cf31COneTwoGround31 j)).2 =
      r*((w T).val (cf31COneTwoTripleUpper31 j) -
        (w T).val (cf31COneTwoTripleGround31 j)).2 := congrArg Prod.snd he
    have g : (cf31COneTwoParentAt31 w (cf31COneTwoGround31 j)).2 = 0 := by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact (cf31COneTwoParentAt_chamber31 w hw).2.1
      · exact (cf31COneTwoParentAt_chamber31 w hw).2.2.1
    have q := cf31COneTwoTriple_groundReal31 j w hw
    change H-(cf31COneTwoParentAt31 w (cf31COneTwoGround31 j)).2 =
      r*(((w T).val (cf31COneTwoTripleUpper31 j)).2 - ((w T).val (cf31COneTwoTripleGround31 j)).2) at e
    rw [g,q,sub_zero,sub_zero] at e
    exact e
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hm : (2/3:ℝ)*u.1^2+2*u.2^2 = 1 := cf31COneTwoTripleDirection_moment31 j w hw
  refine ⟨hd,hh,?_⟩
  have e : (2/3:ℝ)*δ^2+2*H^2 = r^2 := by
    rw [hd,hh]
    calc
      _ = r^2*((2/3:ℝ)*u.1^2+2*u.2^2) := by ring
      _ = r^2 := by rw [hm,mul_one]
  exact ((congrArg Real.sqrt e).trans (Real.sqrt_sq hr)).symm

#print axioms cf31COneTwoTripleDirection_moment31
#print axioms cf31COneTwoActualTripleScale_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
