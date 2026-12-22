import D5GeoKMUniversalOriginalRawMixedFrameAmbientEquiv
import D5GeoKMUniversalOriginalVArbitraryFrameLocalizedRead

/-! Actual mixed 2×16 raw projective atlas cocycle on one common
localization. Both ordered residual double flips and a double first
coordinate flip are canceled by parity. This uses the accepted
coefficient/residual commuting moves and does not insert an extra
denominator into any of the three chart restrictions. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.RawProjectiveMixedSwitch

universe u
variable (R : Type u) [CommRing R]

def slotsXor (L M : Finset (Fin 4)) : Finset (Fin 4) := (L \ M) ∪ (M \ L)

private theorem mem_slotsXor (L M : Finset (Fin 4)) (j : Fin 4) :
    j ∈ slotsXor L M ↔ (j ∈ L ∧ j ∉ M) ∨ (j ∈ M ∧ j ∉ L) := by
  simp only [slotsXor, Finset.mem_union, Finset.mem_sdiff]

private theorem partialSwitch_inverseCoordinate (J L : Finset (Fin 4)) (j : Fin 4) (hj : j ∈ J) :
    partialSwitch R J L (inverseCoordinate R J j) =
      if j ∈ L then coordinate R J j else inverseCoordinate R J j := by
  have h := congrArg (partialSwitch R J L) (coordinate_mul_inverse R J j hj)
  change partialSwitch R J L (coordinate R J j * inverseCoordinate R J j) =
    partialSwitch R J L 1 at h
  rw [map_mul, map_one, partialSwitch_coordinate] at h
  by_cases hL : j ∈ L
  · rw [if_pos hL] at h ⊢
    have he : inverseCoordinate R J j * coordinate R J j = 1 :=
      (mul_comm _ _).trans (coordinate_mul_inverse R J j hj)
    exact (isUnit_of_mul_eq_one _ _ he).mul_left_cancel (h.trans he.symm)
  · rw [if_neg hL] at h ⊢
    have he := coordinate_mul_inverse R J j hj
    exact (isUnit_of_mul_eq_one _ _ he).mul_left_cancel (h.trans he.symm)

theorem partialSwitch_xor (J L M : Finset (Fin 4)) (hL : L ⊆ J) :
    (partialSwitch R J M).comp (partialSwitch R J L) = partialSwitch R J (slotsXor L M) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R J))
  apply MvPolynomial.ringHom_ext
  · intro a
    change partialSwitch R J M (partialSwitch R J L (openRead R J (MvPolynomial.C a))) =
      partialSwitch R J (slotsXor L M) (openRead R J (MvPolynomial.C a))
    simp only [partialSwitch_C]
  · intro j
    change partialSwitch R J M (partialSwitch R J L (coordinate R J j)) =
      partialSwitch R J (slotsXor L M) (coordinate R J j)
    rw [partialSwitch_coordinate R J L j, partialSwitch_coordinate R J (slotsXor L M) j]
    by_cases hl : j ∈ L
    · rw [if_pos hl, partialSwitch_inverseCoordinate R J M j (hL hl)]
      by_cases hm : j ∈ M
      · have hn : j ∉ slotsXor L M := by simp [mem_slotsXor, hl, hm]
        rw [if_pos hm, if_neg hn]
      · have hn : j ∈ slotsXor L M := (mem_slotsXor L M j).mpr (Or.inl ⟨hl, hm⟩)
        rw [if_neg hm, if_pos hn]
    · rw [if_neg hl, partialSwitch_coordinate]
      by_cases hm : j ∈ M
      · have hn : j ∈ slotsXor L M := (mem_slotsXor L M j).mpr (Or.inr ⟨hm, hl⟩)
        rw [if_pos hm, if_pos hn]
      · have hn : j ∉ slotsXor L M := by simp [mem_slotsXor, hl, hm]
        rw [if_neg hm, if_neg hn]

def coefficientToggle (α : R →+* R) (J : Finset (Fin 4)) (toggle : Bool) : Local R J →+* Local R J :=
  if toggle then coefficientChange R α J else RingHom.id _

private theorem coefficientToggle_comp (α : R →+* R) (hα : α.comp α = RingHom.id R)
    (J : Finset (Fin 4)) (a b : Bool) :
    (coefficientToggle R α J b).comp (coefficientToggle R α J a) =
      coefficientToggle R α J (decide (a ≠ b)) := by
  cases a <;> cases b <;> simp [coefficientToggle, coefficientChange_involutive R α hα J]

private theorem coefficientToggle_switch (α : R →+* R) (J L : Finset (Fin 4)) (a : Bool) (hL : L ⊆ J) :
    (coefficientToggle R α J a).comp (partialSwitch R J L) =
      (partialSwitch R J L).comp (coefficientToggle R α J a) := by
  cases a
  · simp [coefficientToggle]
  · exact coefficientChange_partialSwitch_commute R α J L hL

def mixedRawToggle (α : R →+* R) (J L : Finset (Fin 4)) (a : Bool) : Local R J →+* Local R J :=
  (coefficientToggle R α J a).comp (partialSwitch R J L)

theorem mixedRawToggle_cocycle (α : R →+* R) (hα : α.comp α = RingHom.id R)
    (J L M : Finset (Fin 4)) (hL : L ⊆ J) (hM : M ⊆ J) (a b : Bool) :
    (mixedRawToggle R α J M b).comp (mixedRawToggle R α J L a) =
      mixedRawToggle R α J (slotsXor L M) (decide (a ≠ b)) := by
  let c := coefficientToggle R α J a
  let d := coefficientToggle R α J b
  let f := partialSwitch R J L
  let g := partialSwitch R J M
  apply RingHom.ext
  intro z
  have hc := DFunLike.congr_fun (coefficientToggle_switch R α J M a hM) (f z)
  change c (g (f z)) = g (c (f z)) at hc
  have hs := DFunLike.congr_fun (partialSwitch_xor R J L M hL) z
  change g (f z) = partialSwitch R J (slotsXor L M) z at hs
  have ht := DFunLike.congr_fun (coefficientToggle_comp R α hα J a b)
    (partialSwitch R J (slotsXor L M) z)
  change d (c (partialSwitch R J (slotsXor L M) z)) =
    coefficientToggle R α J (decide (a ≠ b)) (partialSwitch R J (slotsXor L M) z) at ht
  change d (g (c (f z))) =
    coefficientToggle R α J (decide (a ≠ b)) (partialSwitch R J (slotsXor L M) z)
  rw [← hc, hs, ht]

#print axioms partialSwitch_xor
#print axioms mixedRawToggle_cocycle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.RawProjectiveMixedSwitch

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual OriginalRatioAmbient RawProjectiveMixedSwitch
universe u

structure RawOriginalProjectiveFrame where
  firstV : Bool
  residual : Fin 4 → Bool

variable (K : Type u) [Field K]

local instance rawMixedFrameCocycleBaseRing : CommRing (FirstRawProjectiveReciprocal K) :=
  inferInstanceAs (CommRing (Localization.Away (firstFullWireRatio K)))

def actualRawProjectiveFrameTransition (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4)) :
    ActualRawMixedFrameAmbient K J →+* ActualRawMixedFrameAmbient K J :=
  mixedRawToggle (FirstRawProjectiveReciprocal K) (firstRawProjectiveFlip K) J
    (originalVFrameDiff a.residual b.residual) (decide (a.firstV ≠ b.firstV))

private theorem rawProjectiveFirst_toggle_parity :
    ∀ a b c : Bool, decide (decide (a ≠ b) ≠ decide (b ≠ c)) = decide (a ≠ c) := by decide

theorem actualRawProjectiveFrame_cocycle (a b c : RawOriginalProjectiveFrame)
    (J : Finset (Fin 4)) (hab : originalVFrameDiff a.residual b.residual ⊆ J)
    (hbc : originalVFrameDiff b.residual c.residual ⊆ J) :
    (actualRawProjectiveFrameTransition K b c J).comp (actualRawProjectiveFrameTransition K a b J) =
      actualRawProjectiveFrameTransition K a c J := by
  let R := FirstRawProjectiveReciprocal K
  let α := firstRawProjectiveFlip K
  let L := originalVFrameDiff a.residual b.residual
  let M := originalVFrameDiff b.residual c.residual
  let N := originalVFrameDiff a.residual c.residual
  have h : slotsXor L M = N := originalVFrameDiff_xor a.residual b.residual c.residual
  change (mixedRawToggle R α J M (decide (b.firstV ≠ c.firstV))).comp
      (mixedRawToggle R α J L (decide (a.firstV ≠ b.firstV))) =
    mixedRawToggle R α J N (decide (a.firstV ≠ c.firstV))
  rw [mixedRawToggle_cocycle R α (firstRawProjectiveFlip_roundtrip K) J L M hab hbc, h,
    rawProjectiveFirst_toggle_parity]

#print axioms actualRawProjectiveFrame_cocycle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
