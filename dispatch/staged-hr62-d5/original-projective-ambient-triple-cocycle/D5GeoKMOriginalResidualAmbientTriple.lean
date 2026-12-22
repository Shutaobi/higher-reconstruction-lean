import D5GeoKMOriginalResidualAmbientTransition

/-! Exact triple transitions in the old four projective ratio coordinates.
On the original common ambient overlap for r≤s≤t, the successive
switches invert disjoint intervals of the same slots. This is a
cocycle on the common affine overlap, not an assertion only on D(P_v). -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
universe u
open W4Universal
open scoped BigOperators
variable (K : Type u) [Field K]

theorem changingSlots_append (r s t : Fin 5) (hrs : r ≤ s) (hst : s ≤ t) :
    changingSlots r s ∪ changingSlots s t = changingSlots r t := by
  ext j
  simp only [Finset.mem_union, mem_changingSlots]
  constructor
  · intro h
    rcases h with h | h
    · exact ⟨h.1, lt_of_lt_of_le h.2 hst⟩
    · exact ⟨hrs.trans h.1, h.2⟩
  · intro h
    by_cases hj : j.castSucc < s
    · exact Or.inl ⟨h.1, hj⟩
    · exact Or.inr ⟨le_of_not_gt hj, h.2⟩

theorem changingSlots_disjoint (r s t : Fin 5) :
    Disjoint (changingSlots r s) (changingSlots s t) := by
  apply Finset.disjoint_left.mpr
  intro j ha hb
  exact (not_lt_of_ge ((mem_changingSlots s t j).mp hb).1)
    ((mem_changingSlots r s j).mp ha).2

def partiallySwitchedCoordinate (J L : Finset (Fin 4)) (j : Fin 4) : AmbientOverlap K J :=
  if j ∈ L then inverseRatioCoordinate K J j else ratioCoordinate K J j
private def partialSwitchWitness (J L : Finset (Fin 4)) (j : Fin 4) : AmbientOverlap K J :=
  if j ∈ L then ratioCoordinate K J j else inverseRatioCoordinate K J j
private theorem partialSwitchWitness_mul (J L : Finset (Fin 4)) (j : Fin 4) (h : j ∈ J) :
    partiallySwitchedCoordinate K J L j * partialSwitchWitness K J L j = 1 := by
  by_cases hj : j ∈ L
  · simp only [partiallySwitchedCoordinate, partialSwitchWitness, if_pos hj]
    exact (mul_comm _ _).trans (ratioCoordinate_mul_inverse K J j h)
  · simp only [partiallySwitchedCoordinate, partialSwitchWitness, if_neg hj]
    exact ratioCoordinate_mul_inverse K J j h

private def partialRaw (J L : Finset (Fin 4)) : Ambient K →+* AmbientOverlap K J :=
  MvPolynomial.eval₂Hom ((ambientOpen K J).comp MvPolynomial.C)
    (partiallySwitchedCoordinate K J L)
private theorem partialRaw_X (J L : Finset (Fin 4)) (j : Fin 4) :
    partialRaw K J L (MvPolynomial.X j) = partiallySwitchedCoordinate K J L j := by
  simp only [partialRaw, MvPolynomial.eval₂Hom_X']
private theorem partialRaw_C (J L : Finset (Fin 4)) (a : OldVChart K) :
    partialRaw K J L (MvPolynomial.C a) = ambientOpen K J (MvPolynomial.C a) := by
  simp only [partialRaw, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
private theorem partialRaw_den_unit (J L : Finset (Fin 4)) :
    IsUnit (partialRaw K J L (switchDenominator K J)) := by
  let a := partialRaw K J L (switchDenominator K J)
  let b := ∏ j ∈ J, partialSwitchWitness K J L j
  have h : a * b = 1 := by
    change partialRaw K J L (switchDenominator K J) * (∏ j ∈ J, partialSwitchWitness K J L j) = 1
    simp only [switchDenominator, map_prod]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro j hj
    rw [partialRaw_X, partialSwitchWitness_mul K J L j hj]
  exact ⟨⟨a, b, h, (mul_comm _ _).trans h⟩, rfl⟩

def partialAmbientSwitch (J L : Finset (Fin 4)) : AmbientOverlap K J →+* AmbientOverlap K J :=
  IsLocalization.Away.lift (S := AmbientOverlap K J) (g := partialRaw K J L)
    (switchDenominator K J) (partialRaw_den_unit K J L)
private theorem partialAmbientSwitch_read (J L : Finset (Fin 4)) (a : Ambient K) :
    partialAmbientSwitch K J L (ambientOpen K J a) = partialRaw K J L a :=
  IsLocalization.Away.lift_eq (S := AmbientOverlap K J) (g := partialRaw K J L)
    (switchDenominator K J) (partialRaw_den_unit K J L) a

theorem partialAmbientSwitch_C (J L : Finset (Fin 4)) (a : OldVChart K) :
    partialAmbientSwitch K J L (ambientOpen K J (MvPolynomial.C a)) =
      ambientOpen K J (MvPolynomial.C a) :=
  (partialAmbientSwitch_read K J L _).trans (partialRaw_C K J L a)
theorem partialAmbientSwitch_ratio (J L : Finset (Fin 4)) (j : Fin 4) :
    partialAmbientSwitch K J L (ratioCoordinate K J j) = partiallySwitchedCoordinate K J L j :=
  (partialAmbientSwitch_read K J L _).trans (partialRaw_X K J L j)

private theorem inverse_of_same_element {R : Type u} [CommRing R] {u a b : R}
    (ha : u * a = 1) (hb : u * b = 1) : a = b := by
  calc
    _ = a * (u * b) := by rw [hb, mul_one]
    _ = (u * a) * b := by ac_rfl
    _ = _ := by rw [ha, one_mul]

theorem partialAmbientSwitch_inverse (J L : Finset (Fin 4)) (j : Fin 4) (hj : j ∈ J) :
    partialAmbientSwitch K J L (inverseRatioCoordinate K J j) =
      (if j ∈ L then ratioCoordinate K J j else inverseRatioCoordinate K J j) := by
  have hu := congrArg (partialAmbientSwitch K J L) (ratioCoordinate_mul_inverse K J j hj)
  rw [map_mul, map_one, partialAmbientSwitch_ratio] at hu
  by_cases h : j ∈ L
  · simp only [partiallySwitchedCoordinate, if_pos h] at hu
    rw [if_pos h]
    exact inverse_of_same_element hu ((mul_comm _ _).trans (ratioCoordinate_mul_inverse K J j hj))
  · simp only [partiallySwitchedCoordinate, if_neg h] at hu
    rw [if_neg h]
    exact inverse_of_same_element hu (ratioCoordinate_mul_inverse K J j hj)

theorem partialAmbientSwitch_whole (J : Finset (Fin 4)) :
    partialAmbientSwitch K J J = ambientProjectiveSwitch K J := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (switchDenominator K J))
  apply MvPolynomial.ringHom_ext
  · intro a
    change partialAmbientSwitch K J J (ambientOpen K J (MvPolynomial.C a)) =
      ambientProjectiveSwitch K J (ambientOpen K J (MvPolynomial.C a))
    rw [partialAmbientSwitch_C, ambientProjectiveSwitch_C]
  · intro j
    change partialAmbientSwitch K J J (ratioCoordinate K J j) =
      ambientProjectiveSwitch K J (ratioCoordinate K J j)
    simp only [partialAmbientSwitch_ratio, ambientProjectiveSwitch_ratio, partiallySwitchedCoordinate,
      switchedCoordinate]

theorem partialAmbientSwitch_disjoint_comp (J L M : Finset (Fin 4)) (hL : L ⊆ J)
    (hLM : Disjoint L M) :
    (partialAmbientSwitch K J M).comp (partialAmbientSwitch K J L) =
      partialAmbientSwitch K J (L ∪ M) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (switchDenominator K J))
  apply MvPolynomial.ringHom_ext
  · intro a
    change partialAmbientSwitch K J M (partialAmbientSwitch K J L
      (ambientOpen K J (MvPolynomial.C a))) = partialAmbientSwitch K J (L ∪ M)
      (ambientOpen K J (MvPolynomial.C a))
    rw [partialAmbientSwitch_C, partialAmbientSwitch_C, partialAmbientSwitch_C]
  · intro j
    change partialAmbientSwitch K J M (partialAmbientSwitch K J L (ratioCoordinate K J j)) =
      partialAmbientSwitch K J (L ∪ M) (ratioCoordinate K J j)
    by_cases hl : j ∈ L
    · have hm : j ∉ M := fun hm => (Finset.disjoint_left.mp hLM) hl hm
      have ht : j ∈ L ∪ M := Finset.mem_union.mpr (Or.inl hl)
      rw [partialAmbientSwitch_ratio, partiallySwitchedCoordinate, if_pos hl,
        partialAmbientSwitch_inverse K J M j (hL hl), if_neg hm,
        partialAmbientSwitch_ratio, partiallySwitchedCoordinate, if_pos ht]
    · rw [partialAmbientSwitch_ratio, partiallySwitchedCoordinate, if_neg hl,
        partialAmbientSwitch_ratio, partialAmbientSwitch_ratio]
      by_cases hm : j ∈ M
      · have ht : j ∈ L ∪ M := Finset.mem_union.mpr (Or.inr hm)
        simp only [partiallySwitchedCoordinate, if_pos hm, if_pos ht]
      · have ht : j ∉ L ∪ M := fun he => (Finset.mem_union.mp he).elim hl hm
        simp only [partiallySwitchedCoordinate, if_neg hm, if_neg ht]

theorem original_ambient_triple_cocycle (r s t : Fin 5) (hrs : r ≤ s) (hst : s ≤ t) :
    (partialAmbientSwitch K (changingSlots r t) (changingSlots s t)).comp
      (partialAmbientSwitch K (changingSlots r t) (changingSlots r s)) =
        ambientProjectiveSwitch K (changingSlots r t) := by
  have hsub : changingSlots r s ⊆ changingSlots r t := by
    intro j hj
    rw [← changingSlots_append r s t hrs hst]
    exact Finset.mem_union.mpr (Or.inl hj)
  rw [partialAmbientSwitch_disjoint_comp K (changingSlots r t) (changingSlots r s)
    (changingSlots s t) hsub (changingSlots_disjoint r s t), changingSlots_append r s t hrs hst,
    partialAmbientSwitch_whole]

#print axioms changingSlots_append
#print axioms changingSlots_disjoint
#print axioms partialAmbientSwitch_inverse
#print axioms partialAmbientSwitch_disjoint_comp
#print axioms original_ambient_triple_cocycle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
