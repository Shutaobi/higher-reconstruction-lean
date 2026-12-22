import HigherReconstruction.DiagonalBRTVCWBoundedSingularStage
import HigherReconstruction.DiagonalBRTVCWOmegaCofaceNaturality
import HigherReconstruction.DiagonalBRTVSYStalkGenericFaceCancel

/-! Actual exterior differential of Y(A,Ω_nc^t B), directly using the
normalized coface with arbitrary target stage t. At t=0 this is the
proved first Yoneda exterior differential. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularExterior
open BoundedCoh (target_eq castComponent)
open BoundedExterior (exteriorSign)
open BoundedSingularStage (Carrier idx displaced_eq)
open GenericTensorDescend (coface)
open OmegaCofaceNaturality (coface_post_stage)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

theorem exterior_index (q : ℤ) (p t : ℕ) (i : ℤ) :
    idx q p t i = idx (q+1) (p+1) t i := by
  simp only [idx, target_eq, displaced_eq, Nat.cast_add, Nat.cast_one]
  omega

def exteriorCast (B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ) :
    stage k (B.term (idx q p t i)) t →ₗ[k] stage k (B.term (idx (q+1) (p+1) t i)) t :=
  atStage k (M:=B.term (idx q p t i)) (N:=B.term (idx (q+1) (p+1) t i)) t
    (castComponent B (exterior_index q p t i))

def exteriorStage (q : ℤ) (t : ℕ) (a : Carrier k A B t q) : Carrier k A B t (q+1)
  | 0, _ => 0
  | p+1, i => exteriorSign k q • (exteriorCast k B q p t i).comp
      (coface k R (A.term i) (N:=B.term (idx q p t i)) p t (a p i))

def exteriorLinear (q : ℤ) (t : ℕ) : Carrier k A B t q →ₗ[k] Carrier k A B t (q+1) where
  toFun := exteriorStage k q t
  map_add' a b := by
    funext p i
    cases p with
    | zero => simp only [exteriorStage, Pi.add_apply, zero_add]
    | succ p => simp only [exteriorStage, Pi.add_apply, map_add, LinearMap.comp_add, smul_add]
  map_smul' c a := by
    funext p i
    cases p with
    | zero => simp only [exteriorStage, Pi.smul_apply, smul_zero]
    | succ p =>
      simp only [exteriorStage, Pi.smul_apply, map_smul, LinearMap.comp_smul, smul_smul]
      rw [mul_comm (exteriorSign k q) c]
      rfl

theorem exterior_first (q : ℤ) (a : BoundedTheta.Carrier k A B q) :
    exteriorStage k (A:=A) (B:=B) q 0 a = BoundedExterior.exterior k (A:=A) (B:=B) q a := by
  funext p i
  cases p with
  | zero => rfl
  | succ p => rfl

private theorem exteriorCast_ordinary (B : BoundedCoh R) (q : ℤ) (p t : ℕ) (i : ℤ) :
    exteriorCast k B q p t i = atStage k (M:=B.term (idx q p t i))
      (N:=B.term (idx (q+1) (p+1) t i)) t (castComponent B (exterior_index q p t i)) := rfl

theorem exterior_stage_square (q : ℤ) (t : ℕ) (a : Carrier k A B t q) :
    exteriorStage k (A:=A) (B:=B) (q+1) t (exteriorStage k (A:=A) (B:=B) q t a) = 0 := by
  funext p i
  cases p with
  | zero => rfl
  | succ p =>
    cases p with
    | zero =>
      simp only [exteriorStage, map_zero, LinearMap.comp_zero, smul_zero, Pi.zero_apply]
    | succ p =>
      have hsq : coface k R (A.term i) (N:=B.term (idx q p t i)) (p+1) t
            (coface k R (A.term i) (N:=B.term (idx q p t i)) p t (a p i)) = 0 :=
        LinearMap.congr_fun (GenericFaceCore.coface_square k (A.term i) (N:=B.term (idx q p t i)) p t)
          (a p i)
      simp only [exteriorStage, map_smul, LinearMap.comp_smul, smul_smul, Pi.zero_apply]
      rw [exteriorCast_ordinary k B q p t i, coface_post_stage, hsq]
      simp only [LinearMap.comp_zero, smul_zero]

#print axioms exteriorLinear
#print axioms exterior_first
#print axioms exterior_stage_square
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularExterior
end
