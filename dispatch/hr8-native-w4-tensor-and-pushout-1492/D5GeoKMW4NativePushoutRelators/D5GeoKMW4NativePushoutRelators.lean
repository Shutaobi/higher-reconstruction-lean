import D5GeoKMW4NativeSpecialization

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

include h

theorem w4NativePushout_scalar (a : Cartan K) :
    F (eCoeff K a) = G (w4CartanNative c i a) := by
  have e := congrArg (fun f : OldVChart K →+* S => f (oldVCoeff K a)) h
  change F (w4UniversalOldToPivot K (oldVCoeff K a)) =
    G (w4OldNative c i (oldVCoeff K a)) at e
  rw [w4UniversalOldToPivot_C, w4OldNative_C] at e
  exact e

theorem w4NativePushout_pq :
    F (p4 K) * F (q4 K) = G (headFactor c i 3) := by
  rw [← F.map_mul, universal_w4_pq, w4NativePushout_scalar c i F G h, w4CartanNative_ell]

theorem w4NativePushout_y :
    G (headYPrime c i) = F (q4 K) * G (fourthTail c i) := by
  have e := congrArg (fun f : OldVChart K →+* S => f (oldVY K)) h
  change F (w4UniversalOldToPivot K (oldVY K)) = G (w4OldNative c i (oldVY K)) at e
  rw [w4UniversalOldToPivot_Y, w4OldNative_Y] at e
  change F (q4 K * eCoeff K (ell K 4)) = G (headYPrime c i) at e
  rw [F.map_mul, w4NativePushout_scalar c i F G h, w4CartanNative_ell] at e
  exact e.symm

theorem w4NativePushout_x :
    G (headXPrime c i) + G (((2 * headFactor c i 0) * headFactor c i 1) * headFactor c i 2) *
      F (p4 K) = 0 := by
  have e := congrArg (fun f : OldVChart K →+* S => f (oldVX K)) h
  change F (w4UniversalOldToPivot K (oldVX K)) = G (w4OldNative c i (oldVX K)) at e
  rw [w4UniversalOldToPivot_X, w4OldNative_X] at e
  change F (-(2 * eCoeff K (headProduct K) * p4 K)) = G (headXPrime c i) at e
  simp only [map_neg, map_mul, map_ofNat, w4NativePushout_scalar c i F G h, headProduct,
    w4CartanNative_ell, mul_assoc] at e
  rw [← e]
  simp only [map_mul, map_ofNat, mul_assoc, neg_add_cancel]

#print axioms w4NativePushout_scalar
#print axioms w4NativePushout_pq
#print axioms w4NativePushout_y
#print axioms w4NativePushout_x

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
end
