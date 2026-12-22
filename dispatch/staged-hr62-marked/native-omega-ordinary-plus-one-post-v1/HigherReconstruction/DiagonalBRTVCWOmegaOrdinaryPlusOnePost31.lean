import HigherReconstruction.DiagonalBRTVCWOmegaTargetShiftFull31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularPost31

/-! Exact degree+1 ordinary postcomposition on the actual singular
Yoneda colimit. The input is a literal native map to B[1]; the true
Ω-target elongation contributes (-1)^t, not an arbitrary shift sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaTargetShift31

open DiagonalTower (Chain)
open BoundedCoh (shiftOne31)
open BoundedSingularStage (Carrier idx)
open BoundedSingularHom (Limit j differential)
open BoundedSingularPostStage (postStage31 postLimit31 post_limit_j31 postFullChain31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

def postOrdinaryPlusOne31 (f : Chain B.cochain (shiftOne31 C).cochain) (q : ℤ) :
    Limit k A B q →ₗ[k] Limit k A C (q+1) :=
  (shiftTargetFull31 k A C q).comp ((postFullChain31 k (A:=A) (B:=B) (C:=shiftOne31 C) f).app q)

theorem postOrdinaryPlusOne_j31 (f : Chain B.cochain (shiftOne31 C).cochain) (q : ℤ) (t : ℕ)
    (a : Carrier k A B t q) :
    postOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=C) f q (j k A B q t a) =
      j k A C (q+1) t (shiftTargetLinear31 k A C q t
        (postStage31 k (A:=A) (B:=B) (C:=shiftOne31 C) f q t a)) := by
  change shiftTargetFull31 k A C q
      (postLimit31 k (A:=A) (B:=B) (C:=shiftOne31 C) f q (j k A B q t a)) = _
  rw [post_limit_j31, shiftTargetFull_j31]

theorem postOrdinaryPlusOne_row31 (f : Chain B.cochain (shiftOne31 C).cochain)
    (q : ℤ) (p t : ℕ) (i : ℤ) (a : Carrier k A B t q) :
    shiftTargetLinear31 k A C q t (postStage31 k (A:=A) (B:=B) (C:=shiftOne31 C) f q t a) p i =
      GenericRaw.eps k t • (targetShiftTerm31 k C q p t i).comp
        ((atStage k (M:=B.term (idx q p t i)) (N:=(shiftOne31 C).term (idx q p t i))
          t (f.app (idx q p t i))).comp (a p i)) := rfl

theorem postOrdinaryPlusOne_d31 (f : Chain B.cochain (shiftOne31 C).cochain)
    (q : ℤ) (x : Limit k A B q) :
    differential k A C (q+1) (postOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=C) f q x) =
      -(postOrdinaryPlusOne31 k (A:=A) (B:=B) (C:=C) f (q+1) (differential k A B q x)) := by
  change differential k A C (q+1) (shiftTargetFull31 k A C q
      ((postFullChain31 k (A:=A) (B:=B) (C:=shiftOne31 C) f).app q x)) =
    -(shiftTargetFull31 k A C (q+1)
      ((postFullChain31 k (A:=A) (B:=B) (C:=shiftOne31 C) f).app (q+1) (differential k A B q x)))
  rw [shiftTargetFull_d31]
  exact congrArg (fun z => -(shiftTargetFull31 k A C (q+1) z))
    ((postFullChain31 k (A:=A) (B:=B) (C:=shiftOne31 C) f).comm q x)

#print axioms postOrdinaryPlusOne_j31
#print axioms postOrdinaryPlusOne_row31
#print axioms postOrdinaryPlusOne_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaTargetShift31
end
