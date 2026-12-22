import HigherReconstruction.DiagonalBRTVCWOmegaCupTransitionZeroCuts31
import HigherReconstruction.DiagonalBRTVCWOmegaBoundedCupLeftTransition31

/-! Rebase the literal bounded stage and row simultaneously by the
two real natural-number equalities induced by the left Ω transition.
No new H⁰ or dg action is chosen by these transports. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt insert)
open BoundedExterior (exteriorSign)
open BoundedSingularStage (Carrier idx transitionStage stageCast)
open scoped BigOperators
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

def cupRowRebaseBoth31 (q i : ℤ) {n n' v v' : ℕ} (hn : n = n') (hv : v = v')
    (f : RowAt k (A.term i) (C.term (idx q n v i)) n v) :
    RowAt k (A.term i) (C.term (idx q n' v' i)) n' v' :=
  cast (congrArg₂ (fun p t : ℕ => RowAt k (A.term i) (C.term (idx q p t i)) p t) hn hv) f

def cupStageRebase31 (q : ℤ) {v v' : ℕ} (hv : v = v') (f : Carrier k A C v q) :
    Carrier k A C v' q := cast (congrArg (fun t => Carrier k A C t q) hv) f

theorem cupStageRebase_at31 (q i : ℤ) {v v' : ℕ} (hv : v = v') (f : Carrier k A C v q) (n : ℕ) :
    cupStageRebase31 k q hv f n i =
      cupRowRebaseBoth31 k q i (rfl : n=n) hv (f n i) := by
  cases hv
  rfl

theorem cupRowRebaseBoth_sum31 (q i : ℤ) {n n' v v' : ℕ}
    (hn : n = n') (hv : v = v') {d : ℕ}
    (f : Fin d → RowAt k (A.term i) (C.term (idx q n v i)) n v) :
    cupRowRebaseBoth31 k q i hn hv (∑ j, f j) =
      ∑ j, cupRowRebaseBoth31 k q i hn hv (f j) := by
  cases hn
  cases hv
  rfl

theorem cupRowRebaseBoth_zero31 (A C : BoundedCoh R) (q i : ℤ)
    {n n' v v' : ℕ} (hn : n = n') (hv : v = v') :
    cupRowRebaseBoth31 k q i hn hv (0 : RowAt k (A.term i) (C.term (idx q n v i)) n v) = 0 := by
  cases hn
  cases hv
  rfl

theorem cupRowRebaseBoth_after_arity31 (q i : ℤ) {n n' v v' : ℕ}
    (hn : n = n') (hv : v = v') (z : RowAt k (A.term i) (C.term (idx q n v i)) n v) :
    cupRowRebaseBoth31 k q i (rfl : n'=n') hv (cupRowRebaseBoth31 k q i hn (rfl : v=v) z) =
      cupRowRebaseBoth31 k q i hn hv z := by
  cases hn
  cases hv
  rfl

theorem cupRowRebaseBoth_apply31 (q i : ℤ) {n n' v v' : ℕ}
    (hn : n = n') (hv : v = v')
    (f : RowAt k (A.term i) (C.term (idx q n v i)) n v) (x : stage k (A.term i) n') :
    cupRowRebaseBoth31 k q i hn hv f x =
      arityCast31 k (C.term (idx q n' v' i)) hv
        (omegaObjCast31 k C v (congrArg₂ (fun p t : ℕ => idx q p t i) hn hv)
          (f (arityCast31 k (A.term i) hn.symm x))) := by
  cases hn
  cases hv
  simp only [cupRowRebaseBoth31,arityCast_refl31,omegaObjCast_refl31,LinearMap.id_apply]
  rfl

#print axioms cupStageRebase_at31
#print axioms cupRowRebaseBoth_sum31
#print axioms cupRowRebaseBoth_zero31
#print axioms cupRowRebaseBoth_after_arity31
#print axioms cupRowRebaseBoth_apply31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
