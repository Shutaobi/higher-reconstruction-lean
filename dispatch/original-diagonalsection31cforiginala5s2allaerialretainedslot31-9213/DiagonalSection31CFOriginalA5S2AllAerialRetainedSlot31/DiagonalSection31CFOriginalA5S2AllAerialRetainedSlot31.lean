import HigherReconstruction.HRMarkedCFActualGroundRankRelative31
import HigherReconstruction.DiagonalSection31CFOrderedSlotIndex31

/-! The cofactor row of the actual all-aerial S₂ collar. This is the
original retained-slot map (sorted original aerial labels and the
literal consecutive original ground block). In the published first-
aerial order it is exactly the ascending finite inclusion omitting
the unique original outside-ground row, including the empty block.
No orientation or compactification theorem is an input. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)

private theorem cf31A5AllAerialCard31 (hAll : F.aerials = Finset.univ) :
    F.aerials.card = b+1 := by
  rw [hAll,Finset.card_univ,Fintype.card_fin]

private theorem cf31A5AllAerialActualAir_rank31 (hAll : F.aerials = Finset.univ)
    (i : Fin F.aerials.card) :
    ((cfActualRealFaceLabels31 F).ia i).val = Fin.cast (cf31A5AllAerialCard31 F hAll) i := by
  let f : Fin F.aerials.card → Fin (b+1) := Fin.cast (cf31A5AllAerialCard31 F hAll)
  have hf (j : Fin F.aerials.card) : f j ∈ F.aerials := by
    rw [hAll]
    exact Finset.mem_univ _
  have e : f = fun j => F.aerials.orderEmbOfFin rfl j :=
    Finset.orderEmbOfFin_unique rfl hf (Fin.cast_strictMono _)
  exact (Finset.coe_orderIsoOfFin_apply F.aerials rfl i).trans (congrFun e i).symm

theorem cf31A5AllAerialInnerGround_rank31 (i : Fin F.grounds.card) :
    ((cfActualRealFaceLabels31 F).ig i).val.val = F.before+i.val := by
  let f (t : Fin F.grounds.card) : Fin m := ⟨F.before+t.val,by
    have hi := t.isLt
    have hb := F.prefix_bound
    omega⟩
  have hm (t : Fin F.grounds.card) : f t ∈ F.grounds := by
    apply (F.interval _).mpr
    change F.before ≤ F.before+t.val ∧ F.before+t.val < F.before+F.grounds.card
    have ht := t.isLt
    omega
  have hs : StrictMono f := by
    intro u v huv
    change F.before+u.val < F.before+v.val
    exact Nat.add_lt_add_left (show u.val < v.val from huv) _
  have e : f = fun j => F.grounds.orderEmbOfFin rfl j :=
    Finset.orderEmbOfFin_unique rfl hm hs
  calc
    _ = (F.grounds.orderEmbOfFin rfl i).val :=
      congrArg Fin.val (Finset.coe_orderIsoOfFin_apply F.grounds rfl i)
    _ = _ := congrArg Fin.val (congrFun e i).symm

theorem cf31A5AllAerialOutsideGround_rank31 (hTwo : m-F.grounds.card+1 = 2)
    (j : {j : Fin m // j ∉ F.grounds}) :
    (F.before = 0 ∧ j.val.val = F.grounds.card) ∨ (F.before = 1 ∧ j.val.val = 0) := by
  let v := cfRealExactGroundOutside31 F j
  have H := cfRealExactGroundOutside_rank31 F j
  change v.val ≠ F.before ∧
    j.val.val = if v.val < F.before then v.val else v.val+F.grounds.card-1 at H
  have hv : v.val < 2 := by
    simpa only [hTwo] using v.isLt
  have hq := (cfRealExactGroundMark31 F).isLt
  rw [cfRealExactGroundMark_rank31 F,hTwo] at hq
  have h : F.before = 0 ∨ F.before = 1 := by omega
  rcases h with h | h
  · have e : v.val = 1 := by have hn := H.1; omega
    left
    refine ⟨h,?_⟩
    have E := H.2
    rw [h,e,if_neg (by decide : ¬ 1 < 0)] at E
    omega
  · have e : v.val = 0 := by have hn := H.1; omega
    right
    refine ⟨h,?_⟩
    have E := H.2
    rw [h,e,if_pos (by decide : 0 < 1)] at E
    exact E

private def cf31A5AllAerialMovingIndex31 (hAll : F.aerials = Finset.univ) (i : Fin b) : Fin b :=
  let p := ((cfActualRealFaceLabels31 F).ia
    (Fin.cast (cf31A5AllAerialCard31 F hAll).symm i.succ)).val
  ⟨p.val-1,by
    have e := cf31A5AllAerialActualAir_rank31 F hAll
      (Fin.cast (cf31A5AllAerialCard31 F hAll).symm i.succ)
    have hp : p.val = i.val+1 := congrArg Fin.val e
    have hi := i.isLt
    omega⟩

private theorem cf31A5AllAerialMovingIndex_same31 (hAll : F.aerials = Finset.univ) (i : Fin b) :
    cf31A5AllAerialMovingIndex31 F hAll i = i := by
  apply Fin.ext
  change (((cfActualRealFaceLabels31 F).ia
    (Fin.cast (cf31A5AllAerialCard31 F hAll).symm i.succ)).val.val-1) = i.val
  have e := cf31A5AllAerialActualAir_rank31 F hAll
    (Fin.cast (cf31A5AllAerialCard31 F hAll).symm i.succ)
  have hp :
      ((cfActualRealFaceLabels31 F).ia
        (Fin.cast (cf31A5AllAerialCard31 F hAll).symm i.succ)).val.val = i.val+1 :=
    congrArg Fin.val e
  rw [hp]
  omega

def cf31A5AllAerialRetainedSlot31 (hAll : F.aerials = Finset.univ) :
    Slot b F.grounds.card → Slot b m
  | .inl (i,v) => .inl (cf31A5AllAerialMovingIndex31 F hAll i,v)
  | .inr i => .inr ((cfActualRealFaceLabels31 F).ig i).val

private theorem cf31A5AllAerialMinorDim31 (hTwo : m-F.grounds.card+1 = 2) :
    2*b+F.grounds.card+1 = 2*b+m := by
  have hb := F.prefix_bound
  omega

theorem cf31A5AllAerialRetainedSlot_succAbove31
    (hAll : F.aerials = Finset.univ) (hTwo : m-F.grounds.card+1 = 2)
    (j : {j : Fin m // j ∉ F.grounds}) (t : Slot b F.grounds.card) :
    let h := cf31A5AllAerialMinorDim31 F hTwo
    Fin.cast h.symm (cf31OrderedSlotEquiv b m (cf31A5AllAerialRetainedSlot31 F hAll t)) =
      (Fin.cast h.symm (cf31OrderedSlotEquiv b m (.inr j.val))).succAbove
        (cf31OrderedSlotEquiv b F.grounds.card t) := by
  let h := cf31A5AllAerialMinorDim31 F hTwo
  let p : Fin (2*b+F.grounds.card+1) :=
    Fin.cast h.symm (cf31OrderedSlotEquiv b m (.inr j.val))
  have hp : p.val = 2*b+j.val.val := cf31OrderedSlotEquiv_position b m (.inr j.val)
  apply Fin.ext
  change position (cf31A5AllAerialRetainedSlot31 F hAll t) =
    (p.succAbove (cf31OrderedSlotEquiv b F.grounds.card t)).val
  rcases t with ⟨i,v⟩ | i
  · let k := cf31OrderedSlotEquiv b F.grounds.card (.inl (i,v))
    have hk : k.val = position (.inl (i,v) : Slot b F.grounds.card) :=
      cf31OrderedSlotEquiv_position b F.grounds.card _
    have hlt : k.castSucc < p := by
      change k.val < p.val
      rw [hk,hp]
      have hi := i.isLt
      cases v <;> simp only [position] <;> omega
    change position (.inl (cf31A5AllAerialMovingIndex31 F hAll i,v) : Slot b m) =
      (p.succAbove k).val
    calc
      _ = position (.inl (i,v) : Slot b m) := congrArg
        (fun r : Fin b => position (.inl (r,v) : Slot b m))
        (cf31A5AllAerialMovingIndex_same31 F hAll i)
      _ = k.val := by cases v <;> exact hk.symm
      _ = (p.succAbove k).val :=
        (congrArg Fin.val (Fin.succAbove_of_castSucc_lt p k hlt)).symm
  · let k := cf31OrderedSlotEquiv b F.grounds.card (.inr i)
    have hk : k.val = 2*b+i.val := cf31OrderedSlotEquiv_position b F.grounds.card _
    have hr : position (cf31A5AllAerialRetainedSlot31 F hAll (.inr i)) =
        2*b+(F.before+i.val) :=
      congrArg (fun v : ℕ => 2*b+v) (cf31A5AllAerialInnerGround_rank31 F i)
    change position (cf31A5AllAerialRetainedSlot31 F hAll (.inr i)) = (p.succAbove k).val
    rw [hr]
    rcases cf31A5AllAerialOutsideGround_rank31 F hTwo j with ⟨hl,hj⟩ | ⟨hl,hj⟩
    · have hlt : k.castSucc < p := by
        change k.val < p.val
        rw [hk,hp,hj]
        exact Nat.add_lt_add_left i.isLt _
      calc
        _ = k.val := by omega
        _ = (p.succAbove k).val :=
          (congrArg Fin.val (Fin.succAbove_of_castSucc_lt p k hlt)).symm
    · have hle : p ≤ k.castSucc := by
        change p.val ≤ k.val
        rw [hk,hp,hj]
        omega
      calc
        _ = k.val+1 := by omega
        _ = (p.succAbove k).val :=
          (congrArg Fin.val (Fin.succAbove_of_le_castSucc p k hle)).symm

#print axioms cf31A5AllAerialInnerGround_rank31
#print axioms cf31A5AllAerialOutsideGround_rank31
#print axioms cf31A5AllAerialRetainedSlot_succAbove31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
