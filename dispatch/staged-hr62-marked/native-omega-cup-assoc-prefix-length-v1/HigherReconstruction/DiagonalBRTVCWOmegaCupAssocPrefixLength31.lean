import HigherReconstruction.DiagonalBRTVCWOmegaCupInternalTensor31
import HigherReconstruction.DiagonalBRTVCWOmegaCupAssocPrefix31

/-! Reindex only the length of a literal tensor prefix. Its relation
with the original arity transport is strictly functorial. These are
the final cast seams needed to compare the two three-cut readings. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R} {p t : ℕ}

theorem arityCast_self_apply31 (M : Coh R) {n : ℕ} (h : n = n) (x : stage k M n) :
    arityCast31 k M h x = x := by
  change arityCast31 k M (rfl : n=n) x = x
  rw [arityCast_refl31,LinearMap.id_apply]

theorem prefixRow_arityCast31 (M : Coh R) {p n : ℕ} (e : p = n) (m : ℕ) :
    prefixRow31 k (arityCast31 k M e) m = arityCast31 k M (congrArg (fun j : ℕ => j+m) e) := by
  cases e
  change prefixRow31 k (arityCast31 k M (rfl : p=p)) m = arityCast31 k M (rfl : p+m=p+m)
  rw [arityCast_refl31,arityCast_refl31]
  have h : (LinearMap.id : RowAt k M M p p) = atStage k (M:=M) (N:=M) p (LinearMap.id : M.M →ₗ[R] M.M) :=
    (atStage_id k (M:=M) p).symm
  rw [h,prefixRow_atStage31,atStage_id]

theorem prefixRow_length_read31 (f : RowAt k M N p t) {n n' : ℕ} (e : n = n')
    (x : stage k M (p+n')) :
    prefixRow31 k f n' x =
      arityCast31 k N (congrArg (fun j : ℕ => t+j) e)
        (prefixRow31 k f n (arityCast31 k M (congrArg (fun j : ℕ => p+j) e.symm) x)) := by
  cases e
  rw [arityCast_self_apply31,arityCast_self_apply31]

#print axioms arityCast_self_apply31
#print axioms prefixRow_arityCast31
#print axioms prefixRow_length_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
