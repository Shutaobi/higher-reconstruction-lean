import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoParentPositiveRange31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoParentScalarSlots31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildScaleRead31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedChildClosureRead31
import Batteries.Tactic.OpenPrivate

/-! Identify the literal original open ellipsoid locus inside its own
closure. For H,D>0 the four actual parent labels are distinct, hence
every retained factor has nonzero native scale and is recovered from
the whole factor. This proves the intrinsic boundary identity without
any chart adapter or additional geometric assertion. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open private cf31COneTwoParentRawGround_zero31 cf31COneTwoParentRawGround_one31
  from HigherReconstruction.DiagonalSection31CFOriginalCOneTwoParentPositiveRange31

private theorem cf31COneTwoWhole_injectiveInterior_read31
    (w : cf31ARRTWOpenEllipsoidClosure31 0 2)
    (hH : 0 < cf31COneTwoParentH31 w.val) (hD : 0 < cf31COneTwoParentD31 w.val) (a : CFDoubleLabels31 0 2) :
    cf31COneTwoParentAt31 w.val a = cf31DoubleOpenPoint
      (cf31COneTwoParentPositiveConfig31 (cf31COneTwoParentX31 w.val)
        (cf31COneTwoParentH31 w.val) (cf31COneTwoParentD31 w.val) hH hD) a := by
  let X := cf31COneTwoParentX31 w.val
  let H := cf31COneTwoParentH31 w.val
  let D := cf31COneTwoParentD31 w.val
  let U := cf31COneTwoParentPositiveConfig31 X H D hH hD
  have e : cf31COneTwoParentAt31 w.val = cf31DoubleOpenPoint U := by
    funext q
    obtain ⟨hp,hq,h₀,h₁⟩ := cf31COneTwoParent_readSlots31 w.val w.property
    rcases q with k | (k | j)
    · have he : k=0 := Fin.ext (by omega)
      subst k
      exact hp
    · have he : k=0 := Fin.ext (by omega)
      subst k
      exact hq
    · rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
      · change cf31COneTwoParentAt31 w.val (cf31COneTwoGround31 0) =
          (cf31COneTwoParentRawGround31 X D 0,0)
        rw [h₀,cf31COneTwoParentRawGround_zero31]
      · change cf31COneTwoParentAt31 w.val (cf31COneTwoGround31 1) =
          (cf31COneTwoParentRawGround31 X D 1,0)
        rw [h₁,cf31COneTwoParentRawGround_one31]
  exact congrFun e a

private theorem cf31COneTwoRetained_eqOfStrictWhole31
    (w z : cf31ARRTWOpenEllipsoidClosure31 0 2)
    (hi : Function.Injective (cf31COneTwoParentAt31 w.val))
    (e : w.val (cf31ARRTWWholeRetained31 0 2) = z.val (cf31ARRTWWholeRetained31 0 2)) :
    w = z := by
  apply Subtype.ext
  funext S
  let B := cf31ARRTWWholeRetained31 0 2
  let hSB : S.val ⊆ B.val := Finset.subset_univ _
  let p (u : CF31ARRTWEllipsoidProduct31 0 2) := cf31ARRTWActualChildInParent31 B S hSB u
  have ep : p w.val = p z.val := by
    funext k
    exact congrArg (fun u : CF31ARRTWEllipsoid (↥B.val) => u.val ⟨k.val,hSB k.property⟩) e
  obtain ⟨i,hiS,j,hjS,hne⟩ := Finset.one_lt_card.mp S.property
  let a : ↥S.val := ⟨i,hiS⟩
  let b : ↥S.val := ⟨j,hjS⟩
  have hsep : p w.val a ≠ p w.val b := by
    intro eq
    have e : cf31COneTwoParentAt31 w.val i = cf31COneTwoParentAt31 w.val j := eq
    exact hne (hi e)
  have hr (u : cf31ARRTWOpenEllipsoidClosure31 0 2) (hs : p u.val a ≠ p u.val b) :
      0 < cf31ARRTWActualChildScale31 B S hSB u.val := by
    let r := cf31ARRTWActualChildScale31 B S hSB u.val
    change 0 < r
    have hn : 0 ≤ r := Real.sqrt_nonneg _
    apply lt_of_le_of_ne hn
    intro h0
    have h := cf31ARRTWActualChildGap_onClosure31 B S hSB a b u.val u.property
    change p u.val a-p u.val b = r • _ at h
    rw [← h0,zero_smul] at h
    exact hs (sub_eq_zero.mp h)
  have hzsep : p z.val a ≠ p z.val b := by
    rw [← ep]
    exact hsep
  apply Subtype.ext
  funext k
  calc
    _ = cf31ARRTWClusterShape31 Finset.univ (p w.val) k :=
      (cf31ARRTWRetainedChild_onClosure31 B S hSB k w.val w.property (hr w hsep)).symm
    _ = cf31ARRTWClusterShape31 Finset.univ (p z.val) k :=
      congrArg (fun a => cf31ARRTWClusterShape31 Finset.univ a k) ep
    _ = _ := cf31ARRTWRetainedChild_onClosure31 B S hSB k z.val z.property (hr z hzsep)

theorem cf31COneTwoNativeBoundary_coordinates31
    (w : cf31ARRTWOpenEllipsoidClosure31 0 2) :
    w.val ∉ Set.range (cf31ARRTWOpenEllipsoid31 (b:=0) (m:=2)) ↔
      cf31COneTwoParentH31 w.val=0 ∨ cf31COneTwoParentD31 w.val=0 := by
  constructor
  · intro hw
    by_contra hb
    have he : cf31COneTwoParentH31 w.val ≠ 0 ∧ cf31COneTwoParentD31 w.val ≠ 0 := not_or.mp hb
    let X := cf31COneTwoParentX31 w.val
    let H := cf31COneTwoParentH31 w.val
    let D := cf31COneTwoParentD31 w.val
    obtain ⟨hH,hD,hS⟩ := cf31COneTwoParent_spherical31 w.val w.property
    have hH' : 0 < H := lt_of_le_of_ne hH (Ne.symm he.1)
    have hD' : 0 < D := lt_of_le_of_ne hD (Ne.symm he.2)
    let U := cf31COneTwoParentPositiveConfig31 X H D hH' hD'
    let z : cf31ARRTWOpenEllipsoidClosure31 0 2 :=
      ⟨cf31ARRTWOpenEllipsoid31 U,subset_closure ⟨U,rfl⟩⟩
    have ezSlots (q : CFDoubleLabels31 0 2) :
        cf31COneTwoParentAt31 z.val q = cf31DoubleOpenPoint U q :=
      cf31COneTwoParentPositive_wholeRead31 X H D hH' hD' hS q
    have ewSlots (q : CFDoubleLabels31 0 2) :
        cf31COneTwoParentAt31 w.val q = cf31DoubleOpenPoint U q :=
      cf31COneTwoWhole_injectiveInterior_read31 w hH' hD' q
    have eq : w.val (cf31ARRTWWholeRetained31 0 2) = z.val (cf31ARRTWWholeRetained31 0 2) := by
      apply Subtype.ext
      funext q
      exact (ewSlots q.val).trans (ezSlots q.val).symm
    have hi : Function.Injective (cf31COneTwoParentAt31 w.val) := by
      intro a b e
      exact cf31DoubleOpenPoint_injective U ((ewSlots a).symm.trans (e.trans (ewSlots b)))
    have e := cf31COneTwoRetained_eqOfStrictWhole31 w z hi eq
    exact hw ⟨U,(congrArg Subtype.val e).symm⟩
  · intro hw hh
    obtain ⟨U,e⟩ := hh
    let V := cf31ARRTWOpenCentred U
    have a (i : CFDoubleLabels31 0 2) : cf31COneTwoParentAt31 w.val i =
        cf31DoubleOpenPoint V i := by
      rw [← e]
      exact cf31ARRTWOpenEllipsoid_wholeRead31 U i
    have hH : 0 < cf31COneTwoParentH31 w.val := by
      unfold cf31COneTwoParentH31
      rw [a cf31COneTwoUpper31]
      exact V.positive 0
    have hD : 0 < cf31COneTwoParentD31 w.val := by
      unfold cf31COneTwoParentD31
      rw [a (cf31COneTwoGround31 1),a (cf31COneTwoGround31 0)]
      exact sub_pos.mpr (V.ordered (show (0:Fin 2)<1 by decide))
    exact hw.elim hH.ne' hD.ne'

#print axioms cf31COneTwoRetained_eqOfStrictWhole31
#print axioms cf31COneTwoNativeBoundary_coordinates31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
