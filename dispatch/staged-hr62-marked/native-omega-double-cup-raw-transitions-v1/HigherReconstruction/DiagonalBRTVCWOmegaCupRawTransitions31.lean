import HigherReconstruction.DiagonalBRTVCWOmegaPositiveCupRow31
import HigherReconstruction.DiagonalBRTVCWOmegaCupPrefixRead31

/-! The two actual raw tensor squares for the Ω transition on either
operand of one original normalized arity cut. No sign or cochain
degree is changed by a length cast. The representative has the real
prefix order from the original (7.1) and (9.1) product. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt prepend insert)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N P : Coh R} {p m t uₒ : ℕ}

def unsignedCupRow31 (f : RowAt k M N p t) (g : RowAt k N P m uₒ) :
    RowAt k M P (p+m) (t+uₒ) :=
  (arityCast31 k P (Nat.add_comm uₒ t)).comp
    ((prefixRow31 k g t).comp
      ((arityCast31 k N (Nat.add_comm t m)).comp (prefixRow31 k f m)))

theorem cupRow_unsigned_read31 (r s : ℤ) (f : RowAt k M N p t) (g : RowAt k N P m uₒ) :
    cupRow31 k r s f g =
      exteriorSign k ((m : ℤ)*r + (t : ℤ)*s) • unsignedCupRow31 k f g := rfl

theorem unsignedCup_trans_first_read31 (f : RowAt k M N p t) (g : RowAt k N P m uₒ)
    (a : R) (x : stage k M (p+m)) :
    arityCast31 k P (prefixAritySwap31 t uₒ)
      (unsignedCupRow31 k (prepend k p t f) g
        (arityCast31 k M (prefixAritySwap31 p m).symm (insert k M (p+m) a x))) =
    insert k P (t+uₒ) a (unsignedCupRow31 k f g x) := by
  let x₀ := prefixRow31 k f m x
  let x₁ := arityCast31 k N (Nat.add_comm t m) x₀
  let y := prefixRow31 k g t x₁
  have hm : arityCast31 k N (Nat.add_comm (t+1) m)
      (arityCast31 k N (prefixAritySwap31 t m).symm (insert k N (t+m) a x₀)) =
      insert k N (m+t) a x₁ := by
    calc
      _ = arityCast31 k N (congrArg Nat.succ (Nat.add_comm t m)) (insert k N (t+m) a x₀) :=
        arityCast_trans_apply31 k N (prefixAritySwap31 t m).symm (Nat.add_comm (t+1) m) _
      _ = _ := arityCast_insert31 k N (Nat.add_comm t m) a x₀
  have ho : arityCast31 k P (prefixAritySwap31 t uₒ)
      (arityCast31 k P (Nat.add_comm uₒ (t+1)) (insert k P (uₒ+t) a y)) =
      insert k P (t+uₒ) a (arityCast31 k P (Nat.add_comm uₒ t) y) := by
    calc
      _ = arityCast31 k P (congrArg Nat.succ (Nat.add_comm uₒ t)) (insert k P (uₒ+t) a y) :=
        arityCast_trans_apply31 k P (Nat.add_comm uₒ (t+1)) (prefixAritySwap31 t uₒ) _
      _ = _ := arityCast_insert31 k P (Nat.add_comm uₒ t) a y
  unfold unsignedCupRow31
  simp only [LinearMap.comp_apply]
  rw [prefixRow_prepend_read31 k f m a x,hm,prefixRow_insert31 k g t a,ho]

theorem unsignedCup_trans_second_read31 (f : RowAt k M N p t) (g : RowAt k N P m uₒ)
    (a : R) (x : stage k M (p+m)) :
    unsignedCupRow31 k f (prepend k m uₒ g) (insert k M (p+m) a x) =
      insert k P (t+uₒ) a (unsignedCupRow31 k f g x) := by
  let x₀ := prefixRow31 k f m x
  let x₁ := arityCast31 k N (Nat.add_comm t m) x₀
  let y := prefixRow31 k g t x₁
  have hm : arityCast31 k N (prefixAritySwap31 m t).symm (insert k N (m+t) a x₁) =
      arityCast31 k N (Nat.add_comm t (m+1)) (insert k N (t+m) a x₀) := by
    calc
      _ = arityCast31 k N (prefixAritySwap31 m t).symm
        (arityCast31 k N (congrArg Nat.succ (Nat.add_comm t m)) (insert k N (t+m) a x₀)) :=
        congrArg (arityCast31 k N (prefixAritySwap31 m t).symm)
          (arityCast_insert31 k N (Nat.add_comm t m) a x₀).symm
      _ = _ := arityCast_trans_apply31 k N (congrArg Nat.succ (Nat.add_comm t m))
        (prefixAritySwap31 m t).symm _
  have ho : arityCast31 k P (Nat.add_comm (uₒ+1) t)
      (arityCast31 k P (prefixAritySwap31 uₒ t).symm (insert k P (uₒ+t) a y)) =
      insert k P (t+uₒ) a (arityCast31 k P (Nat.add_comm uₒ t) y) := by
    calc
      _ = arityCast31 k P (congrArg Nat.succ (Nat.add_comm uₒ t)) (insert k P (uₒ+t) a y) :=
        arityCast_trans_apply31 k P (prefixAritySwap31 uₒ t).symm (Nat.add_comm (uₒ+1) t) _
      _ = _ := arityCast_insert31 k P (Nat.add_comm uₒ t) a y
  unfold unsignedCupRow31
  simp only [LinearMap.comp_apply]
  rw [prefixRow_insert31 k f m a (x:=x),← hm,prefixRow_prepend_read31 k g t a x₁,ho]

#print axioms cupRow_unsigned_read31
#print axioms unsignedCup_trans_first_read31
#print axioms unsignedCup_trans_second_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
