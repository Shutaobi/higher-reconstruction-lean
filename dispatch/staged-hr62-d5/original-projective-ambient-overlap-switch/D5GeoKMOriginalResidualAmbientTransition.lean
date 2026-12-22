import D5GeoKMW4ActualDenseFactorization

/-! The exact affine transition of the four projective ratio lines over
the original old v-chart, before imposing the graph ideal. Passing from
pivot r to s>r flips precisely the slots r≤j<s. This is the ambient
overlap, not just a map on the open where P_v is invertible. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
universe u
open W4Universal
open scoped BigOperators
variable (K : Type u) [Field K]

local instance ambientOldScalarRing : CommRing (OldVChart K) :=
  Ideal.Quotient.commRing (oldVChartIdeal K)

def changingSlots (r s : Fin 5) : Finset (Fin 4) :=
  Finset.univ.filter (fun j => r ≤ j.castSucc ∧ j.castSucc < s)

theorem mem_changingSlots (r s : Fin 5) (j : Fin 4) :
    j ∈ changingSlots r s ↔ r ≤ j.castSucc ∧ j.castSucc < s := by
  simp only [changingSlots, Finset.mem_filter, Finset.mem_univ, true_and]

abbrev Ambient := MvPolynomial (Fin 4) (OldVChart K)
local instance ambientRing : CommRing (Ambient K) :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 4) (OldVChart K)))
local instance ambientSelf : Module (Ambient K) (Ambient K) :=
  @Semiring.toModule (Ambient K) (inferInstanceAs (Semiring (MvPolynomial (Fin 4) (OldVChart K))))
local instance ambientSelfAct : DistribMulAction (Ambient K) (Ambient K) :=
  (ambientSelf K).toDistribMulAction

def switchDenominator (J : Finset (Fin 4)) : Ambient K :=
  ∏ j ∈ J, MvPolynomial.X j

abbrev AmbientOverlap (J : Finset (Fin 4)) := Localization.Away (switchDenominator K J)
def ambientOpen (J : Finset (Fin 4)) : Ambient K →+* AmbientOverlap K J := algebraMap _ _
def ratioCoordinate (J : Finset (Fin 4)) (j : Fin 4) : AmbientOverlap K J :=
  ambientOpen K J (MvPolynomial.X j)
def inverseRatioCoordinate (J : Finset (Fin 4)) (j : Fin 4) : AmbientOverlap K J :=
  ambientOpen K J (∏ k ∈ J.erase j, MvPolynomial.X k) *
    IsLocalization.Away.invSelf (S := AmbientOverlap K J) (switchDenominator K J)

theorem ratioCoordinate_mul_inverse (J : Finset (Fin 4)) (j : Fin 4) (hj : j ∈ J) :
    ratioCoordinate K J j * inverseRatioCoordinate K J j = 1 := by
  have h : (MvPolynomial.X j : Ambient K) * (∏ k ∈ J.erase j, MvPolynomial.X k) =
      switchDenominator K J := Finset.mul_prod_erase _ _ hj
  calc
    _ = ambientOpen K J ((MvPolynomial.X j : Ambient K) * (∏ k ∈ J.erase j, MvPolynomial.X k)) *
        IsLocalization.Away.invSelf (S := AmbientOverlap K J) (switchDenominator K J) := by
      change ambientOpen K J (MvPolynomial.X j) *
        (ambientOpen K J (∏ k ∈ J.erase j, MvPolynomial.X k) *
          IsLocalization.Away.invSelf (S := AmbientOverlap K J) (switchDenominator K J)) = _
      rw [map_mul, mul_assoc]
    _ = 1 := by
      rw [h]
      exact IsLocalization.Away.mul_invSelf (S := AmbientOverlap K J) (switchDenominator K J)

def switchedCoordinate (J : Finset (Fin 4)) (j : Fin 4) : AmbientOverlap K J :=
  if j ∈ J then inverseRatioCoordinate K J j else ratioCoordinate K J j

private def ambientSwapRaw (J : Finset (Fin 4)) : Ambient K →+* AmbientOverlap K J :=
  MvPolynomial.eval₂Hom ((ambientOpen K J).comp MvPolynomial.C) (switchedCoordinate K J)
private theorem ambientSwapRaw_C (J : Finset (Fin 4)) (a : OldVChart K) :
    ambientSwapRaw K J (MvPolynomial.C a) = ambientOpen K J (MvPolynomial.C a) := by
  simp only [ambientSwapRaw, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
private theorem ambientSwapRaw_X (J : Finset (Fin 4)) (j : Fin 4) :
    ambientSwapRaw K J (MvPolynomial.X j) = switchedCoordinate K J j := by
  simp only [ambientSwapRaw, MvPolynomial.eval₂Hom_X']

private theorem ambientSwapRaw_den_mul (J : Finset (Fin 4)) :
    ambientSwapRaw K J (switchDenominator K J) * ambientOpen K J (switchDenominator K J) = 1 := by
  simp only [switchDenominator, map_prod]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j hj
  rw [ambientSwapRaw_X, switchedCoordinate, if_pos hj]
  exact (mul_comm _ _).trans (ratioCoordinate_mul_inverse K J j hj)

private theorem ambientSwapRaw_den_unit (J : Finset (Fin 4)) :
    IsUnit (ambientSwapRaw K J (switchDenominator K J)) := by
  let a := ambientSwapRaw K J (switchDenominator K J)
  let b := ambientOpen K J (switchDenominator K J)
  have h : a * b = 1 := ambientSwapRaw_den_mul K J
  exact ⟨⟨a, b, h, (mul_comm _ _).trans h⟩, rfl⟩

def ambientProjectiveSwitch (J : Finset (Fin 4)) : AmbientOverlap K J →+* AmbientOverlap K J :=
  IsLocalization.Away.lift (S := AmbientOverlap K J) (g := ambientSwapRaw K J)
    (switchDenominator K J) (ambientSwapRaw_den_unit K J)
private theorem ambientProjectiveSwitch_read (J : Finset (Fin 4)) (a : Ambient K) :
    ambientProjectiveSwitch K J (ambientOpen K J a) = ambientSwapRaw K J a :=
  IsLocalization.Away.lift_eq (S := AmbientOverlap K J) (g := ambientSwapRaw K J)
    (switchDenominator K J) (ambientSwapRaw_den_unit K J) a

theorem ambientProjectiveSwitch_C (J : Finset (Fin 4)) (a : OldVChart K) :
    ambientProjectiveSwitch K J (ambientOpen K J (MvPolynomial.C a)) =
      ambientOpen K J (MvPolynomial.C a) :=
  (ambientProjectiveSwitch_read K J _).trans (ambientSwapRaw_C K J a)
theorem ambientProjectiveSwitch_ratio (J : Finset (Fin 4)) (j : Fin 4) :
    ambientProjectiveSwitch K J (ratioCoordinate K J j) = switchedCoordinate K J j :=
  (ambientProjectiveSwitch_read K J _).trans (ambientSwapRaw_X K J j)

theorem ambientProjectiveSwitch_inverse (J : Finset (Fin 4)) (j : Fin 4) (hj : j ∈ J) :
    ambientProjectiveSwitch K J (inverseRatioCoordinate K J j) = ratioCoordinate K J j := by
  have ht := congrArg (ambientProjectiveSwitch K J) (ratioCoordinate_mul_inverse K J j hj)
  rw [map_mul, map_one, ambientProjectiveSwitch_ratio, switchedCoordinate, if_pos hj] at ht
  calc
    _ = ambientProjectiveSwitch K J (inverseRatioCoordinate K J j) *
        (ratioCoordinate K J j * inverseRatioCoordinate K J j) := by
      rw [ratioCoordinate_mul_inverse K J j hj, mul_one]
    _ = ratioCoordinate K J j *
        (inverseRatioCoordinate K J j * ambientProjectiveSwitch K J (inverseRatioCoordinate K J j)) := by
      ac_rfl
    _ = _ := by rw [ht, mul_one]

theorem ambientProjectiveSwitch_twice (J : Finset (Fin 4)) :
    (ambientProjectiveSwitch K J).comp (ambientProjectiveSwitch K J) =
      RingHom.id (AmbientOverlap K J) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (switchDenominator K J))
  apply MvPolynomial.ringHom_ext
  · intro a
    change ambientProjectiveSwitch K J (ambientProjectiveSwitch K J (ambientOpen K J (MvPolynomial.C a))) =
      ambientOpen K J (MvPolynomial.C a)
    rw [ambientProjectiveSwitch_C, ambientProjectiveSwitch_C]
  · intro j
    change ambientProjectiveSwitch K J (ambientProjectiveSwitch K J (ratioCoordinate K J j)) =
      ratioCoordinate K J j
    by_cases h : j ∈ J
    · rw [ambientProjectiveSwitch_ratio, switchedCoordinate, if_pos h, ambientProjectiveSwitch_inverse K J j h]
    · rw [ambientProjectiveSwitch_ratio, switchedCoordinate, if_neg h,
        ambientProjectiveSwitch_ratio, switchedCoordinate, if_neg h]

def originalAmbientTransition (r s : Fin 5) :
    AmbientOverlap K (changingSlots r s) ≃+* AmbientOverlap K (changingSlots r s) :=
  RingEquiv.ofRingHom (ambientProjectiveSwitch K (changingSlots r s))
    (ambientProjectiveSwitch K (changingSlots r s))
    (ambientProjectiveSwitch_twice K (changingSlots r s))
    (ambientProjectiveSwitch_twice K (changingSlots r s))

#print axioms mem_changingSlots
#print axioms ratioCoordinate_mul_inverse
#print axioms ambientProjectiveSwitch_C
#print axioms ambientProjectiveSwitch_ratio
#print axioms ambientProjectiveSwitch_twice
#print axioms originalAmbientTransition

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
