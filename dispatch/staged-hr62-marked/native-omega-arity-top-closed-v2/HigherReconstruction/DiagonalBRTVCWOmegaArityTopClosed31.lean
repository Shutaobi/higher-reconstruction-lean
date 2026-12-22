import HigherReconstruction.DiagonalBRTVCWBoundedSingularLocalComplex31

/-! At the greatest arity of a genuine total-stage cycle, the exterior
cocycle equation is obtained by reading the actual total differential
one arity higher. The internal part keeps arity and vanishes there.
The target cast and the sign are the original ones. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaArityStrip31

open BoundedSingularStage (Carrier idx)
open BoundedSingularStageComplex (stageComplex)
open BoundedSingularInternal (move move_comp move_refl internalStage)
open BoundedSingularExterior (exterior_index exteriorCast exteriorStage)
open BoundedExterior (exteriorSign)
open GenericTensorDescend (coface)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

def aboveZero31 {q : ℤ} {t : ℕ} (a : Carrier k A B t q) (n : ℕ) : Prop :=
  ∀ p : ℕ, n < p → ∀ i : ℤ, a p i = 0

theorem exterior_sign_square31 (q : ℤ) : exteriorSign k q * exteriorSign k q = 1 := by
  by_cases h : q % 2 = 0
  · simp only [exteriorSign, if_pos h, one_mul]
  · simp only [exteriorSign, if_neg h, neg_mul_neg, one_mul]

def exteriorUncast31 (B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ) :
    stage k (B.term (idx (q+1) (p+1) t i)) t →ₗ[k] stage k (B.term (idx q p t i)) t :=
  move k B t (exterior_index q p t i).symm

theorem exterior_cast_uncast31 (B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (x : stage k (B.term (idx (q+1) (p+1) t i)) t) :
    exteriorCast k B q p t i (exteriorUncast31 k B q p t i x) = x := by
  let e := exterior_index q p t i
  change move k B t e (move k B t e.symm x) = x
  rw [move_comp, move_refl, LinearMap.id_apply]

theorem exterior_uncast_cast31 (B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ)
    (x : stage k (B.term (idx q p t i)) t) :
    exteriorUncast31 k B q p t i (exteriorCast k B q p t i x) = x := by
  let e := exterior_index q p t i
  change move k B t e.symm (move k B t e x) = x
  rw [move_comp, move_refl, LinearMap.id_apply]

theorem internal_zero_at_arity31 (q : ℤ) (p t : ℕ) (a : Carrier k A B t q)
    (h : ∀ i : ℤ, a p i = 0) (i : ℤ) :
    internalStage k (A:=A) (B:=B) q t a p i = 0 := by
  rw [internalStage, h i, h (i+1), LinearMap.comp_zero, LinearMap.zero_comp,
    LinearMap.comp_zero, smul_zero, sub_zero]

theorem top_coface_closed31 (q : ℤ) (t n : ℕ) (a : Carrier k A B t q)
    (hd : (stageComplex k A B t).d q a = 0) (hs : aboveZero31 k a n) (i : ℤ) :
    coface k R (A.term i) (N:=B.term (idx q n t i)) n t (a n i) = 0 := by
  have he := congrFun (congrFun hd (n+1)) i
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

#print axioms exterior_sign_square31
#print axioms exterior_cast_uncast31
#print axioms exterior_uncast_cast31
#print axioms internal_zero_at_arity31
#print axioms top_coface_closed31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaArityStrip31
end
