import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring

/-! Surjectivity of the same localized map, preserving the actual
preimage of the denominator and choosing a lift of each numerator. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u v w z
variable {A : Type u} {B : Type v} {L : Type w} {T : Type z}
  [CommRing A] [CommRing B] [CommRing L] [CommRing T] [Algebra A L] [Algebra B T]
  (d : A) (f : A →+* B) [hL : IsLocalization.Away d L] [hT : IsLocalization.Away (f d) T]
  (g : L →+* T)

include hL hT in
theorem actualWallLocalizedMapSurjective
    (hread : ∀ p, g (algebraMap A L p) = algebraMap B T (f p)) (hs : Function.Surjective f) :
    Function.Surjective g := by
  let dt : T := algebraMap B T (f d)
  let z : L := IsLocalization.Away.invSelf (S := L) d
  have hUnit : g z * dt = 1 := by
    have h := congrArg g (IsLocalization.Away.mul_invSelf (S := L) d)
    rw [map_mul, hread, map_one] at h
    exact (mul_comm _ _).trans h
  intro x
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj (S := T) (f d) x
  obtain ⟨p,hp⟩ := hs b
  refine ⟨algebraMap A L p * z^n,?_⟩
  have hu : IsUnit (dt^n) := (IsLocalization.Away.algebraMap_isUnit (S := T) (f d)).pow n
  apply hu.mul_left_inj.mp
  calc
    _ = algebraMap B T b * (g z * dt)^n := by rw [map_mul,map_pow,hread,hp,mul_pow]; ring
    _ = _ := by rw [hUnit,one_pow,mul_one]; exact hb.symm

#print axioms actualWallLocalizedMapSurjective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
