import HigherReconstruction.DiagonalBRTVCWOmegaArityTopClosed31

/-! The actual top coface is closed even for a primitive whose differential is only ordinary. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaArityStrip31

open BoundedSingularStage (Carrier idx)
open BoundedSingularStageComplex (stageDifferential)
open BoundedSingularInternal (move move_comp move_refl internalStage)
open BoundedSingularExterior (exterior_index exteriorCast exteriorStage)
open BoundedExterior (exteriorSign)
open GenericTensorDescend (coface)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

theorem top_coface_of_arityzero_d31 (q : ℤ) (t n : ℕ) (a : Carrier k A B t q)
    (hd : aboveZero31 k (stageDifferential k (A:=A) (B:=B) q t a) 0) (hs : aboveZero31 k a n) (i : ℤ) :
    coface k R (A.term i) (N:=B.term (idx q n t i)) n t (a n i) = 0 := by
  have he := hd (n+1) (Nat.zero_lt_succ n) i
  change internalStage k (A:=A) (B:=B) q t a (n+1) i +
    exteriorStage k (A:=A) (B:=B) q t a (n+1) i = 0 at he
  rw [internal_zero_at_arity31 k q (n+1) t a (hs (n+1) (Nat.lt_succ_self n)) i, zero_add] at he
  let f := coface k R (A.term i) (N:=B.term (idx q n t i)) n t (a n i)
  let g := (exteriorCast k B q n t i).comp f
  change exteriorSign k q • g = 0 at he
  have hg := congrArg
    (fun y : stage k (A.term i) (n+1) →ₗ[k] stage k (B.term (idx (q+1) (n+1) t i)) t =>
      exteriorSign k q • y) he
  change exteriorSign k q • (exteriorSign k q • g) = exteriorSign k q • 0 at hg
  rw [smul_smul, exterior_sign_square31, one_smul, smul_zero] at hg
  apply LinearMap.ext
  intro x
  change f x = 0
  calc
    _ = exteriorUncast31 k B q n t i (exteriorCast k B q n t i (f x)) :=
      (exterior_uncast_cast31 k B q n t i (f x)).symm
    _ = exteriorUncast31 k B q n t i 0 :=
      congrArg (exteriorUncast31 k B q n t i) (LinearMap.congr_fun hg x)
    _ = _ := map_zero _

#print axioms top_coface_of_arityzero_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaArityStrip31
end
