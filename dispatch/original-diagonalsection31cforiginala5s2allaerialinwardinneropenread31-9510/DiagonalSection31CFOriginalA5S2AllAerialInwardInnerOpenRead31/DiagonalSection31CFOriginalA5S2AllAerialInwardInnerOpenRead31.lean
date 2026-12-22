import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInwardInnerChart31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialInnerBlockCoordinateRead31
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Ring

/-! The B-coordinate read applied to an arbitrary original ordered
open configuration. The same original doubled restriction is
centered and divided by one positive Euclidean radius. Removing
its first upper real coordinate and dividing by its first upper
height gives precisely the native first-aerial normalization of
the retained configuration, not a chosen new chart. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped BigOperators Classical

open private cf31ARRTWClusterCenter_map31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidForget31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (ha : 0 < F.aerials.card)
variable (hAll : F.aerials = Finset.univ)

include hAll in

theorem cf31A5AllAerialInwardInnerBlock_openRead31 (U : CFConfPlus31 ℝ b m) :
    let B := cf31A5AllAerialInnerBlock31 F
    let w := (cf31ARRTWOpenEllipsoid31 U B).val
    0 < (w (cf31A5AllAerialInnerBlockFirst31 F ha)).2 ∧
      cf31A5AllAerialInnerBlockRead31 F ha w =
        (cf31A5AllAerialInwardInnerChart31 F ha U).val := by
  intro B w
  let V := cf31A5AllAerialInwardInnerConfig31 F ha U
  let f := cf31A5AllAerialInnerBlockFromLabel31 F ha
  let z := cf31DoubleOpenPoint U
  let a := cf31ARRTWClusterCenter31 B.val z
  let R := cf31ARRTWClusterRadius31 B.val z
  let d := (V.air 0).2
  have hd : 0 < d := V.positive 0
  have hR : 0 < R := cf31ARRTWClusterRadius_pos31 B.val B.property z (cf31DoubleOpenPoint_injective U)
  have hz (q : CFDoubleLabels31 (F.aerials.card-1) F.grounds.card) :
      z (f q).val = cf31DoubleOpenPoint V q := by
    rcases q with i | (i | i) <;> rfl
  let E := cf31A5AllAerialInnerBlockLabelEquiv31 F ha hAll
  let s : ↥B.val ↪ CFDoubleLabels31 b m := ⟨Subtype.val,Subtype.val_injective⟩
  have hs : (Finset.univ : Finset ↥B.val).map s = B.val := by
    ext i
    constructor
    · intro hi
      obtain ⟨t,_,ht⟩ := Finset.mem_map.mp hi
      change t.val = i at ht
      rw [← ht]
      exact t.property
    · intro hi
      exact Finset.mem_map.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩
  have ha₂ : a.2 = 0 := by
    have sumEq : (∑ t : ↥B.val, (z t.val).2) =
        ∑ q : CFDoubleLabels31 (F.aerials.card-1) F.grounds.card, (cf31DoubleOpenPoint V q).2 := by
      calc
        _ = ∑ t : ↥B.val, (cf31DoubleOpenPoint V (E t)).2 := by
          apply Finset.sum_congr rfl
          intro t _
          have e := hz (E t)
          change z (E.symm (E t)).val = cf31DoubleOpenPoint V (E t) at e
          rw [Equiv.symm_apply_apply] at e
          exact congrArg (fun p : ℝ × ℝ => p.2) e
        _ = _ := Equiv.sum_comp E (fun q => (cf31DoubleOpenPoint V q).2)
    have sumZero : (∑ q : CFDoubleLabels31 (F.aerials.card-1) F.grounds.card,
        (cf31DoubleOpenPoint V q).2) = 0 := by
      simp only [Fintype.sum_sum_type]
      change (∑ i : Fin (F.aerials.card-1+1), (V.air i).2) +
        ((∑ i : Fin (F.aerials.card-1+1), -(V.air i).2) +
          (∑ _ : Fin F.grounds.card, (0:ℝ))) = 0
      rw [Finset.sum_const_zero,add_zero,Finset.sum_neg_distrib,add_neg_cancel]
    change (cf31ARRTWClusterCenter31 B.val z).2 = 0
    rw [← hs,cf31ARRTWClusterCenter_map31]
    change (∑ t : ↥B.val, (z t.val).2) / ((Finset.univ : Finset ↥B.val).card:ℝ) = 0
    rw [sumEq,sumZero,zero_div]
  have hread (i : ↥B.val) : w i = cf31ARRTWClusterShape31 B.val z i.val :=
    cf31ARRTWOpenEllipsoid_rawRead31 U B i
  have hfirst : (w (f (.inl 0))).2 = R⁻¹*d := by
    rw [hread]
    change R⁻¹*((z (f (.inl 0)).val).2-a.2) = R⁻¹*d
    rw [hz,ha₂,sub_zero]
    rfl
  have hp : 0 < R⁻¹*d := mul_pos (inv_pos.mpr hR) hd
  refine ⟨?_,?_⟩
  · change 0 < (w (f (.inl 0))).2
    rw [hfirst]
    exact hp
  have hreal (q : CFDoubleLabels31 (F.aerials.card-1) F.grounds.card) :
      ((w (f q)).1-(w (f (.inl 0))).1) / (w (f (.inl 0))).2 =
        ((cf31DoubleOpenPoint V q).1 - (V.air 0).1) / d := by
    rw [hfirst,hread,hread]
    change (R⁻¹*((z (f q).val).1-a.1)-R⁻¹*((z (f (.inl 0)).val).1-a.1))/(R⁻¹*d) = _
    rw [hz,hz]
    change (R⁻¹*((cf31DoubleOpenPoint V q).1-a.1)-R⁻¹*((V.air 0).1-a.1))/(R⁻¹*d) = _
    have e : R⁻¹*((cf31DoubleOpenPoint V q).1-a.1)-R⁻¹*((V.air 0).1-a.1) =
        R⁻¹*((cf31DoubleOpenPoint V q).1-(V.air 0).1) := by ring
    rw [e,mul_div_mul_left _ _ (inv_ne_zero hR.ne')]
  have him (q : CFDoubleLabels31 (F.aerials.card-1) F.grounds.card) :
      (w (f q)).2 / (w (f (.inl 0))).2 = (cf31DoubleOpenPoint V q).2 / d := by
    rw [hfirst,hread]
    change (R⁻¹*((z (f q).val).2-a.2))/(R⁻¹*d) = _
    rw [hz,ha₂,sub_zero,mul_div_mul_left _ _ (inv_ne_zero hR.ne')]
  funext t
  rcases t with ⟨i,c⟩ | i
  · cases c
    · exact hreal (.inl i.succ)
    · exact him (.inl i.succ)
  · exact hreal (.inr (.inr i))

#print axioms cf31A5AllAerialInwardInnerBlock_openRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
