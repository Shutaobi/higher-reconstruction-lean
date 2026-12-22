import HigherReconstruction.DiagonalBRTVCWOmegaCupExteriorTwistedCoface31
import HigherReconstruction.DiagonalBRTVCWOmegaCupRawTransitions31

/-! The exterior differential of the original unsigned cut is the
ordinary telescoping commutator for its two actual tensor-prefix
maps, including both original arity casts. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt insert)
open GenericTensorDescend (coface)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N P : Coh R} {p m t uₒ : ℕ}

theorem unsignedCup_coface_factor31 (f : RowAt k M N p t) (g : RowAt k N P m uₒ)
    (a : R) (x : stage k M (p+m)) :
    coface k R M (p+m) (t+uₒ) (unsignedCupRow31 k f g) (insert k M (p+m) a x) =
      arityCast31 k P (Nat.add_comm uₒ t)
        (prefixRow31 k g t (arityCast31 k N (Nat.add_comm t m)
          (coface k R M (p+m) (t+m) (prefixRow31 k f m) (insert k M (p+m) a x)))) +
      arityCast31 k P (Nat.add_comm uₒ t)
        (coface k R N (m+t) (uₒ+t) (prefixRow31 k g t)
          (insert k N (m+t) a (arityCast31 k N (Nat.add_comm t m) (prefixRow31 k f m x)))) := by
  simp only [coface_twisted_commutator_apply31,unsignedCupRow31,LinearMap.comp_apply,
    map_sub,arityCast_acts_apply31]
  abel

theorem coface_middle_rebase31 (N : Coh R) (m t : ℕ) (a : R) (x : stage k N (t+m)) :
    arityCast31 k N (prefixAritySwap31 m t).symm
      (insert k N (m+t) a (arityCast31 k N (Nat.add_comm t m) x)) =
      arityCast31 k N (Nat.add_comm t (m+1)) (insert k N (t+m) a x) := by
  calc
    _ = arityCast31 k N (prefixAritySwap31 m t).symm
        (arityCast31 k N (congrArg Nat.succ (Nat.add_comm t m)) (insert k N (t+m) a x)) :=
      congrArg (arityCast31 k N (prefixAritySwap31 m t).symm)
        (arityCast_insert31 k N (Nat.add_comm t m) a x).symm
    _ = _ := arityCast_trans_apply31 k N (congrArg Nat.succ (Nat.add_comm t m))
        (prefixAritySwap31 m t).symm _

#print axioms unsignedCup_coface_factor31
#print axioms coface_middle_rebase31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
