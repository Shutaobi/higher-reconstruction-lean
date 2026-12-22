import D5ActualAffineCBHIdempotentCornerScalar
import D5ActualAffineCBHRepDeltaCornerBlock

/-! Evaluation on any actual marked rank-one idempotent gives an
algebra map on its genuine corner, with the correct corner unit. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)

universe u v w
variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]
variable {S : Type w} [CommRing S] [Algebra R S]
variable (e : A) [Fact (e * e = e)] (f : A →ₐ[R] Mat S) (he : f e = E S none)

def markedCornerEntry : IdempotentCorner.Carrier e →ₐ[R] S where
  toFun a := f a.val 0 0
  map_zero' :=
    congrArg (fun M : Mat S => M 0 0) f.toRingHom.map_zero
  map_one' := by
    calc
      _ = E S none 0 0 := by rw [IdempotentCorner.one_val e, he]
      _ = _ := Matrix.single_apply_same 0 0 _
  map_add' a b :=
    congrArg (fun M : Mat S => M 0 0) (f.toRingHom.map_add a.val b.val)
  map_mul' a b := by
    have hL : E S none * f a.val = f a.val := by
      simpa only [map_mul, he] using congrArg f a.property.1
    have hR : f a.val * E S none = f a.val := by
      simpa only [map_mul, he] using congrArg f a.property.2
    calc
      _ = (f a.val * f b.val) 0 0 :=
        congrArg (fun M : Mat S => M 0 0) (f.toRingHom.map_mul a.val b.val)
      _ = _ := extendingMatrix_entry_mul (f b.val) hL hR
  commutes' r := by
    change f ((algebraMap R (IdempotentCorner.Carrier e) r).val) 0 0 = _
    rw [IdempotentCorner.algebraMap_val e R, map_mul, f.commutes, he]
    exact extendingMatrix_scalar_entry r

theorem markedCornerEntry_apply (a : IdempotentCorner.Carrier e) :
    markedCornerEntry e f he a = f a.val 0 0 :=
  rfl

#print axioms markedCornerEntry
#print axioms markedCornerEntry_apply
end UniversalDelta
