import HigherReconstruction.DiagonalBRTVCWOmegaPositiveCupRow31

/-! Genuine original complex-term transports for cup rows. The
term cast is the same BoundedCoh.castComponent occurring in (9.1).
The middle endpoint may move only by the actual equality of term
indices, not by an arbitrary linear or cohomology isomorphism. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt insert)
open BoundedCoh (castComponent)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R} {p m t uₒ : ℕ}

def omegaObjCast31 (C : BoundedCoh R) (n : ℕ) {i j : ℤ} (e : i = j) :
    RowAt k (C.term i) (C.term j) n n :=
  atStage k n (castComponent C e)

theorem omegaObjCast_refl31 (C : BoundedCoh R) (n : ℕ) (i : ℤ) :
    omegaObjCast31 k C n (rfl : i = i) = LinearMap.id :=
  atStage_id k (M:=C.term i) n

theorem omegaObjCast_comp_apply31 (C : BoundedCoh R) (n : ℕ) {i j l : ℤ}
    (e : i = j) (e' : j = l) (x : stage k (C.term i) n) :
    omegaObjCast31 k C n e' (omegaObjCast31 k C n e x) =
      omegaObjCast31 k C n (e.trans e') x := by
  cases e
  cases e'
  simp only [omegaObjCast_refl31,LinearMap.id_apply]

theorem omegaObjCast_insert31 (C : BoundedCoh R) {i j : ℤ} (e : i = j)
    (n : ℕ) (a : R) (x : stage k (C.term i) n) :
    omegaObjCast31 k C (n+1) e (insert k (C.term i) n a x) =
      insert k (C.term j) n a (omegaObjCast31 k C n e x) := by
  cases e
  simp only [omegaObjCast_refl31,LinearMap.id_apply]

theorem omegaObjCast_arityCast31 (C : BoundedCoh R) {i j : ℤ} (e : i = j)
    {n n' : ℕ} (h : n = n') (x : stage k (C.term i) n) :
    arityCast31 k (C.term j) h (omegaObjCast31 k C n e x) =
      omegaObjCast31 k C n' e (arityCast31 k (C.term i) h x) := by
  cases h
  simp only [arityCast_refl31,LinearMap.id_apply]

theorem cupRow_targetRel31 (C : BoundedCoh R) {i j : ℤ} (e : i = j)
    (r s : ℤ) (f : RowAt k M N p t) (g : RowAt k N (C.term i) m uₒ) :
    cupRow31 k r s f ((omegaObjCast31 k C uₒ e).comp g) =
      (omegaObjCast31 k C (t+uₒ) e).comp (cupRow31 k r s f g) := by
  cases e
  simp only [omegaObjCast_refl31,LinearMap.id_comp]

theorem cupRow_middleRel31 (B C : BoundedCoh R) (ψ : ℤ → ℤ) {i j : ℤ} (e : i = j)
    (r s : ℤ) (f : RowAt k M (B.term i) p t)
    (g : (l : ℤ) → RowAt k (B.term l) (C.term (ψ l)) m uₒ) :
    cupRow31 k r s ((omegaObjCast31 k B t e).comp f) (g j) =
      (omegaObjCast31 k C (t+uₒ) (congrArg ψ e)).comp (cupRow31 k r s f (g i)) := by
  cases e
  simp only [omegaObjCast_refl31,LinearMap.id_comp]

#print axioms omegaObjCast_refl31
#print axioms omegaObjCast_comp_apply31
#print axioms omegaObjCast_insert31
#print axioms omegaObjCast_arityCast31
#print axioms cupRow_targetRel31
#print axioms cupRow_middleRel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
