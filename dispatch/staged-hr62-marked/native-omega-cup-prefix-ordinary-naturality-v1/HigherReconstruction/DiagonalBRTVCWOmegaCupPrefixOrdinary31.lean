import HigherReconstruction.DiagonalBRTVCWOmegaCupPrefixRead31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularStage

/-! Exact multiplicativity of the literal tensor prefix, and the
same prefix on an ordinary module map agrees with the verified
original atStage. These bridge the new cup with the existing
ordinary action and the three native internal differentials. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt insert)
open GenericTensorDescend (ext_packed)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N P : Coh R} {p t uₒ : ℕ}

theorem prefixRow_comp31 (f : RowAt k M N p t) (g : RowAt k N P t uₒ) (n : ℕ) :
    prefixRow31 k (g.comp f) n = (prefixRow31 k g n).comp (prefixRow31 k f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply ext_packed k R M (stage k P (uₒ+(n+1))) (p+(n+1))
    intro w x
    rw [GenericRaw.pack_succ]
    let y := GenericRaw.pack k M (p+n) (Fin.tail w) x
    change prefixRow31 k (g.comp f) (n+1) (insert k M (p+n) (w 0) y) =
      prefixRow31 k g (n+1) (prefixRow31 k f (n+1) (insert k M (p+n) (w 0) y))
    rw [prefixRow_insert31 k (g.comp f) n,prefixRow_insert31 k f n,prefixRow_insert31 k g n]
    exact congrArg (insert k P (uₒ+n) (w 0)) (LinearMap.congr_fun ih y)

theorem prefixRow_atZero31 (f : M.M →ₗ[R] N.M) (n : ℕ) :
    (arityCast31 k N (Nat.zero_add n)).comp
      ((prefixRow31 k (atZero k (M:=M) (N:=N) f) n).comp
        (arityCast31 k M (Nat.zero_add n).symm)) =
      atStage k (M:=M) (N:=N) n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply ext_packed k R M (stage k N (n+1)) (n+1)
    intro w x
    rw [GenericRaw.pack_succ]
    let c := w 0
    let y := GenericRaw.pack k M n (Fin.tail w) x
    let G := atZero k (M:=M) (N:=N) f
    have h₁ : arityCast31 k M (Nat.zero_add (n+1)).symm (insert k M n c y) =
        insert k M (0+n) c (arityCast31 k M (Nat.zero_add n).symm y) :=
      arityCast_insert31 k M (Nat.zero_add n).symm c y
    have h₂ (z : stage k N (0+n)) :
        arityCast31 k N (Nat.zero_add (n+1)) (insert k N (0+n) c z) =
          insert k N n c (arityCast31 k N (Nat.zero_add n) z) :=
      arityCast_insert31 k N (Nat.zero_add n) c z
    change arityCast31 k N (Nat.zero_add (n+1))
      (prefixRow31 k G (n+1) (arityCast31 k M (Nat.zero_add (n+1)).symm (insert k M n c y))) =
      insert k N n c (atStage k n f y)
    rw [h₁,prefixRow_insert31 k G n,h₂]
    exact congrArg (insert k N n c) (LinearMap.congr_fun ih y)

#print axioms prefixRow_comp31
#print axioms prefixRow_atZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
