import HigherReconstruction.DiagonalSection31CFOriginalA5S2PositiveAmbientGerm31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialRetainedSlot31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialTwoGroundOuter31

/-! Exact inner-coordinate read of the same original normalized
all-aerial collar after the genuine ambient ingress. The cast
from the already constructed factor chart uses only its all-air
cardinality. The target slots are the original retained slots. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Topology Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)

theorem cf31A5AllAerialFactorCard_read31 (hAll : F.aerials = Finset.univ) :
    F.aerials.card = b+1 := by
  rw [hAll,Finset.card_univ,Fintype.card_fin]

def cf31A5AllAerialAmbientSlot31 (hAll : F.aerials = Finset.univ) :
    Slot b F.grounds.card → Slot (F.aerials.card-1) F.grounds.card
  | .inl (i,v) => .inl (Fin.cast (by rw [cf31A5AllAerialFactorCard_read31 F hAll]; rfl) i,v)
  | .inr i => .inr i

private theorem cf31A5AllAerialOriginalLabel_read31
    (hAll : F.aerials = Finset.univ) (i : Fin F.aerials.card) :
    ((cfActualRealFaceLabels31 F).ia i).val = Fin.cast (cf31A5AllAerialFactorCard_read31 F hAll) i := by
  let f : Fin F.aerials.card → Fin (b+1) := Fin.cast (cf31A5AllAerialFactorCard_read31 F hAll)
  have hf (j : Fin F.aerials.card) : f j ∈ F.aerials := by
    rw [hAll]
    exact Finset.mem_univ _
  have e : f = fun j => F.aerials.orderEmbOfFin rfl j :=
    Finset.orderEmbOfFin_unique rfl hf (Fin.cast_strictMono _)
  exact (Finset.coe_orderIsoOfFin_apply F.aerials rfl i).trans (congrFun e i).symm

private theorem cf31A5AllAerialActualRetainedAir_read31
    (hAll : F.aerials = Finset.univ) (i : Fin b) (v : Bool) :
    cf31A5AllAerialRetainedSlot31 F hAll (.inl (i,v)) = .inl (i,v) := by
  unfold cf31A5AllAerialRetainedSlot31
  apply congrArg Sum.inl
  apply Prod.ext
  · apply Fin.ext
    change (((cfActualRealFaceLabels31 F).ia
      (Fin.cast _ i.succ)).val.val - 1) = i.val
    have q := congrArg Fin.val (cf31A5AllAerialOriginalLabel_read31 F hAll
      (Fin.cast (cf31A5AllAerialFactorCard_read31 F hAll).symm i.succ))
    change (((cfActualRealFaceLabels31 F).ia
      (Fin.cast (cf31A5AllAerialFactorCard_read31 F hAll).symm i.succ)).val.val) = i.val+1 at q
    rw [q]
    omega
  · rfl

def cf31A5ActualPositiveAmbientPrinted31 (ha : 0 < F.aerials.card)
    (y : (cfRealNearOuter31 F h).X (K:=ℝ)) (z : CF31A5PositiveAmbient31 F) : Chart ℝ b m :=
  if hz : z ∈ cf31A5PositiveAmbientBasic31 F then
    let p := cf31A5PositiveAmbientInput31 F h ha y ⟨z,hz⟩
    if hp : cf31A5ActualPositiveAdmissible31 F h p then
      cfNormalizeAffineRaw31 (cfRealActualNearConfig31 F h p.1.1 p.1.2 p.2.val p.2.property hp)
    else 0
  else 0

theorem cf31A5ActualPositiveAmbientPrinted_retained31 (ha : 0 < F.aerials.card)
    (hAll : F.aerials = Finset.univ) (y : (cfRealNearOuter31 F h).X (K:=ℝ))
    (z : cf31A5PositiveAmbientBasic31 F)
    (hz : cf31A5ActualPositiveAdmissible31 F h (cf31A5PositiveAmbientInput31 F h ha y z))
    (t : Slot b F.grounds.card) :
    cf31A5ActualPositiveAmbientPrinted31 F h ha y z.val (cf31A5AllAerialRetainedSlot31 F hAll t) =
      z.val.1 (cf31A5AllAerialAmbientSlot31 F hAll t) := by
  let p := cf31A5PositiveAmbientInput31 F h ha y z
  let x : OpenChart ℝ (F.aerials.card-1) F.grounds.card := ⟨z.val.1,z.property.1⟩
  let S := cfRealNearInner31 F h
  let U := cfRealActualNearConfig31 F h p.1.1 p.1.2 p.2.val p.2.property hz
  let W := cfNormalizeAffineRaw31 U
  have hX : p.1.1 = cf31A5PositiveFactorChart31 S ha x := rfl
  have hr := cf31A5AllAerialTwoGroundOuter_normalizedRead31 F h p.1.1 p.1.2 hAll
    p.2.val p.2.property hz
  have he : cf31A5ActualPositiveAmbientPrinted31 F h ha y z.val = W := by
    unfold cf31A5ActualPositiveAmbientPrinted31
    rw [dif_pos z.property]
    change (if hp : cf31A5ActualPositiveAdmissible31 F h p then
      cfNormalizeAffineRaw31 (cfRealActualNearConfig31 F h p.1.1 p.1.2 p.2.val p.2.property hp)
      else 0) = W
    exact dif_pos hz
  rw [he]
  rcases t with ⟨i,v⟩ | i
  · rw [cf31A5AllAerialActualRetainedAir_read31 F hAll]
    let j : Fin (F.aerials.card-1) := Fin.cast
      (by rw [cf31A5AllAerialFactorCard_read31 F hAll]; rfl) i
    let k : Fin F.aerials.card := Fin.cast (Nat.sub_add_cancel ha) j.succ
    have hi : i.succ ∈ F.aerials := by
      rw [hAll]
      exact Finset.mem_univ _
    have hk : ((cfActualRealFaceLabels31 F).ia k).val = i.succ := by
      rw [cf31A5AllAerialOriginalLabel_read31 F hAll]
      apply Fin.ext
      rfl
    have hj : (cfActualRealFaceLabels31 F).ia.symm ⟨i.succ,hi⟩ = k := by
      apply (cfActualRealFaceLabels31 F).ia.injective
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext hk.symm
    have r : aerial W i.succ = cfRealFactorPoint31 S p.1.1 (.inl k) :=
      (hr.1 i.succ hi).trans (congrArg (fun j => cfRealFactorPoint31 S p.1.1 (.inl j)) hj)
    rw [hX] at r
    have e : aerial W i.succ = aerial x.val j.succ :=
      r.trans (cf31A5PositiveFactorChart_point31 S ha x (.inl j.succ))
    cases v
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  · let j : ↥F.grounds := (cfActualRealFaceLabels31 F).ig i
    have hj : (cfActualRealFaceLabels31 F).ig.symm j = i :=
      (cfActualRealFaceLabels31 F).ig.symm_apply_apply i
    have E : W (.inr j.val) = (cfRealFactorPoint31 S p.1.1 (.inr i)).1 :=
      (hr.2.1 j.val j.property).trans
        (congrArg (fun t => (cfRealFactorPoint31 S p.1.1 (.inr t)).1) hj)
    rw [hX] at E
    exact E.trans (congrArg Prod.fst (cf31A5PositiveFactorChart_point31 S ha x (.inr i)))

theorem cf31A5ActualPositiveAmbientPrinted_outside31 (ha : 0 < F.aerials.card)
    (hAll : F.aerials = Finset.univ) (y : (cfRealNearOuter31 F h).X (K:=ℝ))
    (z : cf31A5PositiveAmbientBasic31 F)
    (hz : cf31A5ActualPositiveAdmissible31 F h (cf31A5PositiveAmbientInput31 F h ha y z))
    (j : {j : Fin m // j ∉ F.grounds}) :
    cf31A5ActualPositiveAmbientPrinted31 F h ha y z.val (.inr j.val) = (-1 : ℝ)^F.before / z.val.2 := by
  unfold cf31A5ActualPositiveAmbientPrinted31
  rw [dif_pos z.property]
  let p := cf31A5PositiveAmbientInput31 F h ha y z
  change (if hp : cf31A5ActualPositiveAdmissible31 F h p then
    cfNormalizeAffineRaw31 (cfRealActualNearConfig31 F h p.1.1 p.1.2 p.2.val p.2.property hp)
    else 0) (.inr j.val) = _
  rw [dif_pos hz]
  exact (cf31A5AllAerialTwoGroundOuter_normalizedRead31 F h p.1.1 p.1.2 hAll
    p.2.val p.2.property hz).2.2 j

#print axioms cf31A5AllAerialAmbientSlot31
#print axioms cf31A5ActualPositiveAmbientPrinted_retained31
#print axioms cf31A5ActualPositiveAmbientPrinted_outside31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
