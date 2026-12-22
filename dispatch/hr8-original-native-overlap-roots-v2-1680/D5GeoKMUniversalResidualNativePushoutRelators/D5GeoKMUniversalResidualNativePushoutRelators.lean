import D5GeoKMUniversalResidualNativeSpecialization

/-! The three literal native relators of each original residual pivot
follow from agreement on the actual unlocalized old v-chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open W4Universal W4NativeSpecialization
universe u v
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r : Fin 5)
variable {S : Type v} [CommRing S]
variable (F : EAt K r →+* S) (G : VChart c i →+* S)
variable (h : F.comp (oldToResidual K r) = G.comp (w4OldNative c i))

include h

theorem nativeAtPushout_scalar (a : Cartan K) :
    F (eAtCoeff K r a) = G (w4CartanNative c i a) := by
  have e := congrArg (fun f : OldVChart K →+* S => f (oldVCoeff K a)) h
  change F (oldToResidual K r (oldVCoeff K a)) =
    G (w4OldNative c i (oldVCoeff K a)) at e
  rw [oldToResidual_C, w4OldNative_C] at e
  exact e

theorem nativeAtPushout_pq :
    F (pAt K r) * F (qAt K r) = G (headFactor c i r) := by
  rw [← F.map_mul, universal_residual_pq, nativeAtPushout_scalar c i r F G h, w4CartanNative_ell]

theorem nativeAtPushout_y :
    G (headYPrime c i) = F (qAt K r) * G (nativeSuffixAt c i r) := by
  have e := congrArg (fun f : OldVChart K →+* S => f (oldVY K)) h
  change F (oldToResidual K r (oldVY K)) = G (w4OldNative c i (oldVY K)) at e
  rw [oldToResidual_Y, w4OldNative_Y] at e
  change F (qAt K r * eAtCoeff K r (suffixAt K r)) = G (headYPrime c i) at e
  rw [F.map_mul, nativeAtPushout_scalar c i r F G h] at e
  exact e.symm

theorem nativeAtPushout_x :
    G (headXPrime c i) + G (2 * nativePrefixAt c i r) * F (pAt K r) = 0 := by
  have e := congrArg (fun f : OldVChart K →+* S => f (oldVX K)) h
  change F (oldToResidual K r (oldVX K)) = G (w4OldNative c i (oldVX K)) at e
  rw [oldToResidual_X, w4OldNative_X] at e
  change F (-(2 * eAtCoeff K r (prefixAt K r) * pAt K r)) = G (headXPrime c i) at e
  simp only [map_neg, map_mul, map_ofNat, nativeAtPushout_scalar c i r F G h] at e
  rw [← e]
  simp only [nativePrefixAt, map_mul, map_ofNat, neg_add_cancel]

#print axioms nativeAtPushout_scalar
#print axioms nativeAtPushout_pq
#print axioms nativeAtPushout_y
#print axioms nativeAtPushout_x

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
