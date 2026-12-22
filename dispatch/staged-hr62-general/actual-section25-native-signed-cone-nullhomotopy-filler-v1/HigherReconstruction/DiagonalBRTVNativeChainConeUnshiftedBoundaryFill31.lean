import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31
import HigherReconstruction.DiagonalBRTVNativeBoundedHomotopy

/-! Evaluate the actual signed cone matrix on its two summands.
The input is the explicit unshifted row of a nullhomotopy, not a
triangulated exactness or existence assertion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

open NativeHomotopy (NativeHomotopic)

/-- The explicit equation obtained from a homotopy on the signed
predecessor of this exact cone, before quotienting. -/
structure ActualNativeConeUnshiftedBoundaryRows31 {A B T : BoundedCoh R}
    (f : A ⟶ B) (c : A ⟶ T) where
  row : ∀ i, (chainCone31 f).cochain.X i →ₗ[R] T.cochain.X i
  equation : ∀ (i : ℤ) (b : B.cochain.X i) (a : A.cochain.X (i+1)),
    (show Chain A.cochain T.cochain from c).app (i+1) a =
      T.cochain.d i (row i (b,a)) - row (i+1) ((chainCone31 f).cochain.d i (b,a))

def actualNativeConeUnshiftedFillMap31 {A B T : BoundedCoh R}
    {f : A ⟶ B} {c : A ⟶ T} (H : ActualNativeConeUnshiftedBoundaryRows31 f c) : B ⟶ T :=
  (show Chain B.cochain T.cochain from {
    app i := -((H.row i).comp (LinearMap.inl R _ _))
    comm i b := by
      let F : Chain A.cochain B.cochain := f
      let C : Chain A.cochain T.cochain := c
      have h := H.equation i b 0
      change C.app (i+1) 0 = T.cochain.d i (H.row i (b,0)) -
        H.row (i+1) (B.cochain.d i b + F.app (i+1) 0, -A.cochain.d (i+1) 0) at h
      simp only [map_zero, add_zero, neg_zero] at h
      have hh := sub_eq_zero.mp h.symm
      change T.cochain.d i (-(H.row i (b,0))) = -(H.row (i+1) (B.cochain.d i b,0))
      rw [map_neg, hh] })

theorem actualNativeConeUnshiftedFill_homotopy31 {A B T : BoundedCoh R}
    {f : A ⟶ B} {c : A ⟶ T} (H : ActualNativeConeUnshiftedBoundaryRows31 f c) :
    NativeHomotopic (A:=A) (B:=T) c (f ≫ actualNativeConeUnshiftedFillMap31 H) := by
  let F : Chain A.cochain B.cochain := f
  let C : Chain A.cochain T.cochain := c
  refine ⟨fun i => (H.row i).comp (LinearMap.inr R _ _), ?_⟩
  intro i a
  have h := H.equation i 0 a
  change C.app (i+1) a =
    T.cochain.d i (H.row i (0,a)) -
      H.row (i+1) (B.cochain.d i 0 + F.app (i+1) a, -A.cochain.d (i+1) a) at h
  rw [map_zero, zero_add] at h
  let b := F.app (i+1) a
  let z := A.cochain.d (i+1) a
  have hp : (b,-z) = ((b,0) : B.cochain.X (i+1) × A.cochain.X (i+1+1)) - (0,z) :=
    Prod.ext (sub_zero b).symm (zero_sub z).symm
  have hs : H.row (i+1) (b,-z) = H.row (i+1) (b,0) - H.row (i+1) (0,z) :=
    (congrArg (H.row (i+1)) hp).trans ((H.row (i+1)).map_sub _ _)
  change C.app (i+1) a - (-(H.row (i+1) (b,0))) =
    T.cochain.d i (H.row i (0,a)) + H.row (i+1) (0,z)
  change C.app (i+1) a = T.cochain.d i (H.row i (0,a)) - H.row (i+1) (b,-z) at h
  rw [h, hs]
  abel

#print axioms actualNativeConeUnshiftedFillMap31
#print axioms actualNativeConeUnshiftedFill_homotopy31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
