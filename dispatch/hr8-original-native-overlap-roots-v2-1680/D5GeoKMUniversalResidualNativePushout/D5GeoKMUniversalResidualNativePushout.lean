import D5GeoKMUniversalResidualNativePushoutRelators

/-! The native chart is the pushout of the actual universal residual pivot
along the original completed v-chart map, without localizing P_v. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open W4Universal W4NativeSpecialization
universe u v
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r : Fin 5)
variable {S : Type v} [CommRing S]
variable (F : EAt K r →+* S) (G : VChart c i →+* S)
variable (h : F.comp (oldToResidual K r) = G.comp (w4OldNative c i))

private def pushVar : Bool → S
  | false => F (pAt K r)
  | true => F (qAt K r)
private def pushRaw : MvPolynomial Bool (VChart c i) →+* S :=
  MvPolynomial.eval₂Hom G (pushVar r F)

private theorem pushRaw_C (a : VChart c i) :
    pushRaw c i r F G (MvPolynomial.C a) = G a := by
  simp only [pushRaw, MvPolynomial.eval₂Hom_C]
private theorem pushRaw_X (j : Bool) :
    pushRaw c i r F G (MvPolynomial.X j) = pushVar r F j := by
  simp only [pushRaw, MvPolynomial.eval₂Hom_X']

include h in
private theorem pushRaw_kills : nativePivotAtIdeal c i r ≤ RingHom.ker (pushRaw c i r F G) := by
  apply Ideal.span_le.mpr
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with e | e | e
  · subst z
    apply RingHom.mem_ker.mpr
    rw [map_sub, map_mul, pushRaw_X, pushRaw_X, pushRaw_C]
    exact sub_eq_zero.mpr (nativeAtPushout_pq c i r F G h)
  · subst z
    apply RingHom.mem_ker.mpr
    rw [map_sub, map_mul, pushRaw_X, pushRaw_C, pushRaw_C]
    exact sub_eq_zero.mpr (nativeAtPushout_y c i r F G h)
  · subst z
    apply RingHom.mem_ker.mpr
    rw [map_add, map_mul, pushRaw_C, pushRaw_C, pushRaw_X]
    exact nativeAtPushout_x c i r F G h

include h in
def nativeAtPushoutLift : NativePivotAt c i r →+* S :=
  Ideal.Quotient.lift (nativePivotAtIdeal c i r) (pushRaw c i r F G)
    (fun _ hh => RingHom.mem_ker.mp (pushRaw_kills c i r F G h hh))

private theorem pushLift_C (a : VChart c i) :
    nativeAtPushoutLift c i r F G h (nativeAtCoeff c i r a) = G a := by
  simpa only [nativeAtPushoutLift, nativeAtCoeff, nativeAtMk, RingHom.comp_apply,
    Ideal.Quotient.lift_mk] using pushRaw_C c i r F G a
private theorem pushLift_P :
    nativeAtPushoutLift c i r F G h (nativeAtP c i r) = F (pAt K r) := by
  simpa only [nativeAtPushoutLift, nativeAtP, nativeAtMk, Ideal.Quotient.lift_mk,
    pushVar] using pushRaw_X c i r F G false
private theorem pushLift_Q :
    nativeAtPushoutLift c i r F G h (nativeAtQ c i r) = F (qAt K r) := by
  simpa only [nativeAtPushoutLift, nativeAtQ, nativeAtMk, Ideal.Quotient.lift_mk,
    pushVar] using pushRaw_X c i r F G true

theorem nativeAtPushoutLift_old :
    (nativeAtPushoutLift c i r F G h).comp (nativeAtCoeff c i r) = G := by
  apply RingHom.ext
  intro a
  exact pushLift_C c i r F G h a

theorem nativeAtPushoutLift_universal :
    (nativeAtPushoutLift c i r F G h).comp (residualNative c i r) = F := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change nativeAtPushoutLift c i r F G h (residualNative c i r (eAtCoeff K r a)) = F (eAtCoeff K r a)
    rw [residualNative_C, pushLift_C, nativeAtPushout_scalar c i r F G h]
  · intro j
    cases j
    · change nativeAtPushoutLift c i r F G h (residualNative c i r (pAt K r)) = F (pAt K r)
      rw [residualNative_P, pushLift_P]
    · change nativeAtPushoutLift c i r F G h (residualNative c i r (qAt K r)) = F (qAt K r)
      rw [residualNative_Q, pushLift_Q]

theorem nativeAtPushoutLift_unique (M : NativePivotAt c i r →+* S)
    (hG : M.comp (nativeAtCoeff c i r) = G) (hF : M.comp (residualNative c i r) = F) :
    M = nativeAtPushoutLift c i r F G h := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change M (nativeAtCoeff c i r a) = nativeAtPushoutLift c i r F G h (nativeAtCoeff c i r a)
    rw [pushLift_C]
    exact congrArg (fun f : VChart c i →+* S => f a) hG
  · intro j
    cases j
    · change M (nativeAtP c i r) = nativeAtPushoutLift c i r F G h (nativeAtP c i r)
      have e := congrArg (fun f : EAt K r →+* S => f (pAt K r)) hF
      change M (residualNative c i r (pAt K r)) = F (pAt K r) at e
      rw [residualNative_P] at e
      rw [pushLift_P]
      exact e
    · change M (nativeAtQ c i r) = nativeAtPushoutLift c i r F G h (nativeAtQ c i r)
      have e := congrArg (fun f : EAt K r →+* S => f (qAt K r)) hF
      change M (residualNative c i r (qAt K r)) = F (qAt K r) at e
      rw [residualNative_Q] at e
      rw [pushLift_Q]
      exact e

include h in
theorem nativeAtPushout_existsUnique :
    ∃! M : NativePivotAt c i r →+* S, M.comp (nativeAtCoeff c i r) = G ∧
      M.comp (residualNative c i r) = F := by
  refine ⟨nativeAtPushoutLift c i r F G h,
    ⟨nativeAtPushoutLift_old c i r F G h, nativeAtPushoutLift_universal c i r F G h⟩, ?_⟩
  intro M hM
  exact nativeAtPushoutLift_unique c i r F G h M hM.1 hM.2

#print axioms nativeAtPushoutLift_old
#print axioms nativeAtPushoutLift_universal
#print axioms nativeAtPushoutLift_unique
#print axioms nativeAtPushout_existsUnique

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
end
