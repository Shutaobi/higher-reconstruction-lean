import HigherReconstruction.D5GeoMOVSpaces
import HigherReconstruction.D5GeoCornerCenter

/-!
Matrix corners without coordinates. The supported side on the left
is a space of maps *to* the image of the idempotent; the side on the
right is a space of maps *from* it. Both dimensions are computed.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace GenericRank
namespace EndSpace
open Moment.MOV Odd
universe u
variable {F M N : Type u} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (e : Module.End F M)

theorem hom_dim [Module.Finite F M] [Module.Finite F N] :
    Module.finrank F (M →ₗ[F] N) = Module.finrank F M * Module.finrank F N := by
  let b := Module.Free.chooseBasis F M
  let l : (_ → N) ≃ₗ[F] (M →ₗ[F] N) := b.constr F
  rw [← l.finrank_eq,Module.finrank_pi_fintype,Module.finrank_eq_card_basis b]
  simp

theorem fixed (idem : e*e=e) (v : LinearMap.range e) : e v.val = v.val := by
  obtain ⟨x,hx⟩ := v.property
  rw [← hx,← Module.End.mul_apply,idem]

def to_image (idem : e*e=e) : out F e ≃ₗ[F] (M →ₗ[F] LinearMap.range e) where
  toFun f := f.val.codRestrict (LinearMap.range e) (fun x =>
    ⟨f.val x,DFunLike.congr_fun (show e*f.val=f.val from f.property) x⟩)
  invFun f := ⟨(LinearMap.range e).subtype.comp f,by
    change e * _ = _
    exact LinearMap.ext fun x => fixed e idem (f x)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def from_image (idem : e*e=e) : into F e ≃ₗ[F] (LinearMap.range e →ₗ[F] M) where
  toFun f := f.val.comp (LinearMap.range e).subtype
  invFun f := ⟨f.comp e.rangeRestrict,by
    change (f.comp e.rangeRestrict) * e = (f.comp e.rangeRestrict)
    apply LinearMap.ext
    intro x
    exact congrArg f (Subtype.ext (DFunLike.congr_fun idem x))⟩
  left_inv f := Subtype.ext (show f.val*e=f.val from f.property)
  right_inv f := LinearMap.ext fun x => congrArg f (Subtype.ext (fixed e idem x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dimensions [Module.Finite F M] (idem : e*e=e)
    (seven : Module.finrank F M=7) (two : Module.finrank F (LinearMap.range e)=2) :
    Module.finrank F (Module.End F M)=49 ∧ Module.finrank F (out F e)=14 ∧
    Module.finrank F (into F e)=14 := by
  rw [(to_image e idem).finrank_eq,(from_image e idem).finrank_eq]
  change Module.finrank F (M →ₗ[F] M)=49 ∧ _
  rw [hom_dim,hom_dim,hom_dim,seven,two]
  decide

end EndSpace

end GenericRank
end HigherReconstruction.D5Contact.Formal.Geometry
