import HigherReconstruction.DiagonalBRTVCWOmegaCupPrefixOrdinary31
import HigherReconstruction.DiagonalBRTVCWOmegaPositiveCupRow31

/-! If either cut has the original Θ arity-zero/stage-zero ordinary
map, the same normalized cup row reads the original native ordinary
pre- or post-composition. In particular the genuine unit is the
original Θ of the identity (not a separate chosen unit). -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N P : Coh R} {p t : ℕ}

theorem cupRow_postOrdinary31 (r : ℤ) (f : RowAt k M N p t) (g : N.M →ₗ[R] P.M)
    (x : stage k M p) :
    cupRow31 k r 0 f (atZero k (M:=N) (N:=P) g) x = atStage k t g (f x) := by
  have hsign : exteriorSign k (((0 : ℕ) : ℤ)*r+(t : ℤ)*0) = 1 := by
    simp [exteriorSign]
  unfold cupRow31
  rw [hsign,one_smul]
  exact LinearMap.congr_fun (prefixRow_atZero31 k g t) (f x)

theorem cupRow_preOrdinary31 (s : ℤ) (f : M.M →ₗ[R] N.M) (g : RowAt k N P p t)
    (x : stage k M p) :
    arityCast31 k P (Nat.zero_add t)
      (cupRow31 k 0 s (atZero k (M:=M) (N:=N) f) g
        (arityCast31 k M (Nat.zero_add p).symm x)) =
      g (atStage k p f x) := by
  have hsign : exteriorSign k ((p : ℤ)*0+((0 : ℕ) : ℤ)*s) = 1 := by
    simp [exteriorSign]
  unfold cupRow31
  rw [hsign,one_smul]
  let z := arityCast31 k N (Nat.zero_add p)
    (prefixRow31 k (atZero k (M:=M) (N:=N) f) p (arityCast31 k M (Nat.zero_add p).symm x))
  have h₁ : z = atStage k p f x :=
    LinearMap.congr_fun (prefixRow_atZero31 k f p) x
  change arityCast31 k P (Nat.zero_add t)
    (arityCast31 k P (Nat.zero_add t).symm (g z)) = _
  rw [arityCast_symm_apply31 k P (Nat.zero_add t).symm,h₁]

#print axioms cupRow_postOrdinary31
#print axioms cupRow_preOrdinary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
