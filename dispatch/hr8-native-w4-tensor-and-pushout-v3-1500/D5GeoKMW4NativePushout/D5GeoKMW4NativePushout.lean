import D5GeoKMW4NativePushoutRelators

/-!
The fourth native pivot is the pushout of the actual universal E4 over the
same universal old C_v along its marked completed-base map. This establishes
the ring universal property on the entire chart, with no inversion of
Pᵥ and no claimed commutation of image formation with base change.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
open W4Universal
universe u v
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})
variable {S : Type v} [CommRing S]
variable (F : E4 K →+* S) (G : VChart c i →+* S)
variable (h : F.comp (w4UniversalOldToPivot K) = G.comp (w4OldNative c i))

private def pushVar : Bool → S
  | false => F (p4 K)
  | true => F (q4 K)
private def pushRaw : MvPolynomial Bool (VChart c i) →+* S :=
  MvPolynomial.eval₂Hom G (pushVar F)

private theorem pushRaw_C (a : VChart c i) :
    pushRaw c i F G (MvPolynomial.C a) = G a := by
  simp only [pushRaw, MvPolynomial.eval₂Hom_C]
private theorem pushRaw_X (j : Bool) :
    pushRaw c i F G (MvPolynomial.X j) = pushVar F j := by
  simp only [pushRaw, MvPolynomial.eval₂Hom_X']

include h in
private theorem pushRaw_kills : fourthPivotIdeal c i ≤ RingHom.ker (pushRaw c i F G) := by
  apply Ideal.span_le.mpr
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with e | e | e
  · subst z
    apply RingHom.mem_ker.mpr
    rw [map_sub, map_mul, pushRaw_X, pushRaw_X, pushRaw_C]
    exact sub_eq_zero.mpr (w4NativePushout_pq c i F G h)
  · subst z
    apply RingHom.mem_ker.mpr
    rw [map_sub, map_mul, pushRaw_X, pushRaw_C, pushRaw_C]
    exact sub_eq_zero.mpr (w4NativePushout_y c i F G h)
  · subst z
    apply RingHom.mem_ker.mpr
    rw [map_add, map_mul, pushRaw_C, pushRaw_C, pushRaw_X]
    exact w4NativePushout_x c i F G h

include h in
def w4NativePivotPushoutLift : FourthPivot c i →+* S :=
  Ideal.Quotient.lift (fourthPivotIdeal c i) (pushRaw c i F G)
    (fun _ hh => RingHom.mem_ker.mp (pushRaw_kills c i F G h hh))

private theorem pushLift_C (a : VChart c i) :
    w4NativePivotPushoutLift c i F G h (fourthPivotScalar c i a) = G a := by
  simpa only [w4NativePivotPushoutLift, fourthPivotScalar, fourthPivotMk, RingHom.comp_apply,
    Ideal.Quotient.lift_mk] using pushRaw_C c i F G a
private theorem pushLift_P :
    w4NativePivotPushoutLift c i F G h (fourthPivotP c i) = F (p4 K) := by
  simpa only [w4NativePivotPushoutLift, fourthPivotP, fourthPivotMk, Ideal.Quotient.lift_mk,
    pushVar] using pushRaw_X c i F G false
private theorem pushLift_Q :
    w4NativePivotPushoutLift c i F G h (fourthPivotQ c i) = F (q4 K) := by
  simpa only [w4NativePivotPushoutLift, fourthPivotQ, fourthPivotMk, Ideal.Quotient.lift_mk,
    pushVar] using pushRaw_X c i F G true

theorem w4NativePivotPushoutLift_old :
    (w4NativePivotPushoutLift c i F G h).comp (fourthPivotScalar c i) = G := by
  apply RingHom.ext
  intro a
  exact pushLift_C c i F G h a

theorem w4NativePivotPushoutLift_universal :
    (w4NativePivotPushoutLift c i F G h).comp (w4PivotNative c i) = F := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change w4NativePivotPushoutLift c i F G h (w4PivotNative c i (eCoeff K a)) = F (eCoeff K a)
    rw [w4PivotNative_C, pushLift_C, w4NativePushout_scalar c i F G h]
  · intro j
    cases j
    · change w4NativePivotPushoutLift c i F G h (w4PivotNative c i (p4 K)) = F (p4 K)
      rw [w4PivotNative_P, pushLift_P]
    · change w4NativePivotPushoutLift c i F G h (w4PivotNative c i (q4 K)) = F (q4 K)
      rw [w4PivotNative_Q, pushLift_Q]

theorem w4NativePivotPushoutLift_unique (M : FourthPivot c i →+* S)
    (hG : M.comp (fourthPivotScalar c i) = G) (hF : M.comp (w4PivotNative c i) = F) :
    M = w4NativePivotPushoutLift c i F G h := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change M (fourthPivotScalar c i a) = w4NativePivotPushoutLift c i F G h (fourthPivotScalar c i a)
    rw [pushLift_C]
    exact congrArg (fun f : VChart c i →+* S => f a) hG
  · intro j
    cases j
    · change M (fourthPivotP c i) = w4NativePivotPushoutLift c i F G h (fourthPivotP c i)
      have e := congrArg (fun f : E4 K →+* S => f (p4 K)) hF
      change M (w4PivotNative c i (p4 K)) = F (p4 K) at e
      rw [w4PivotNative_P] at e
      rw [pushLift_P]
      exact e
    · change M (fourthPivotQ c i) = w4NativePivotPushoutLift c i F G h (fourthPivotQ c i)
      have e := congrArg (fun f : E4 K →+* S => f (q4 K)) hF
      change M (w4PivotNative c i (q4 K)) = F (q4 K) at e
      rw [w4PivotNative_Q] at e
      rw [pushLift_Q]
      exact e

include h in
theorem w4NativePivotPushout_existsUnique :
    ∃! M : FourthPivot c i →+* S, M.comp (fourthPivotScalar c i) = G ∧
      M.comp (w4PivotNative c i) = F := by
  refine ⟨w4NativePivotPushoutLift c i F G h,
    ⟨w4NativePivotPushoutLift_old c i F G h, w4NativePivotPushoutLift_universal c i F G h⟩, ?_⟩
  intro M hM
  exact w4NativePivotPushoutLift_unique c i F G h M hM.1 hM.2

#print axioms w4NativePivotPushoutLift_old
#print axioms w4NativePivotPushoutLift_universal
#print axioms w4NativePivotPushoutLift_unique
#print axioms w4NativePivotPushout_existsUnique

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
end
