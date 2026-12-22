import HigherReconstruction.DiagonalBRTVCWBoundedExterior
import HigherReconstruction.DiagonalBRTVCWCofaceNaturality
import HigherReconstruction.DiagonalBRTVSYStalkGenericFaceCancel

/-! The full arity-raising square is the existing normalized coface
square at t=0, with the genuine R-linear endpoint cast moved through
the second coface. No bounded support or k-finiteness is assumed. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedExteriorSquare
open BoundedCoh (target castComponent)
open BoundedTheta (Carrier effectiveDegree)
open BoundedExterior (exterior exteriorCast exteriorIndex)
open GenericTensorDescend (coface)
open CofaceNaturality (coface_post)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

private theorem exteriorCast_ordinary (B : BoundedCoh R) (q : ℤ) (p : ℕ) (i : ℤ) :
    exteriorCast k B q p i =
      atZero k (M:=B.term (target i (effectiveDegree q p)))
        (N:=B.term (target i (effectiveDegree (q+1) (p+1))))
        (castComponent B (exteriorIndex q p i)) := rfl

theorem exterior_square (q : ℤ) (a : Carrier k A B q) :
    BoundedExterior.exterior k (A:=A) (B:=B) (q+1) (BoundedExterior.exterior k (A:=A) (B:=B) q a) = 0 := by
  funext p i
  cases p with
  | zero => rfl
  | succ p =>
    cases p with
    | zero =>
      simp only [BoundedExterior.exterior, map_zero, LinearMap.comp_zero, smul_zero, Pi.zero_apply]
    | succ p =>
      have hsq : coface k R (A.term i) (N:=B.term (target i (effectiveDegree q p))) (p+1) 0
            (coface k R (A.term i) (N:=B.term (target i (effectiveDegree q p))) p 0 (a p i)) = 0 :=
        LinearMap.congr_fun
          (GenericFaceCore.coface_square k (A.term i) (N:=B.term (target i (effectiveDegree q p))) p 0)
          (a p i)
      simp only [BoundedExterior.exterior, map_smul, LinearMap.comp_smul, smul_smul, Pi.zero_apply]
      rw [exteriorCast_ordinary k B q p i, coface_post, hsq]
      simp only [LinearMap.comp_zero, smul_zero]

#print axioms exterior_square
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedExteriorSquare
end
