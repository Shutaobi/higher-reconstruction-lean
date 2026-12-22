import HigherReconstruction.DiagonalBRTVCWOmegaPositiveCupRow31

/-! Each cut of the normalized composition belongs to the literal
full bounded SY carrier with the original cochain degree. Both
factors have arbitrary Ω-stage and arbitrary arity. The target
transport is the same native BoundedCoh.castComponent used by
the verified original differential and Ω transition. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt insert)
open BoundedExterior (exteriorSign)
open BoundedCoh (target target_eq castComponent)
open BoundedSingularStage (Carrier idx displaced_eq)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem cupIdx31 (r s : ℤ) (p m t uₒ : ℕ) (i : ℤ) :
    idx s m uₒ (idx r p t i) = idx (r+s) (p+m) (t+uₒ) i := by
  simp only [idx, target_eq, displaced_eq, Nat.cast_add]
  omega

def cupOutCast31 (C : BoundedCoh R) (r s : ℤ) (p m t uₒ : ℕ) (i : ℤ) :
    RowAt k (C.term (idx s m uₒ (idx r p t i))) (C.term (idx (r+s) (p+m) (t+uₒ) i))
      (t+uₒ) (t+uₒ) :=
  atStage k (t+uₒ) (castComponent C (cupIdx31 r s p m t uₒ i))

def boundedCupCut31 (r s : ℤ) (t uₒ p m : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ) :
    RowAt k (A.term i) (C.term (idx (r+s) (p+m) (t+uₒ) i)) (p+m) (t+uₒ) :=
  (cupOutCast31 k C r s p m t uₒ i).comp
    (cupRow31 k r s (a p i) (b m (idx r p t i)))

theorem boundedCupCut_both_positive_one31 (r s : ℤ)
    (a : Carrier k A B 1 r) (b : Carrier k B C 1 s) (i : ℤ) (c d : R)
    (x : stage k (A.term i) 0) :
    boundedCupCut31 k r s 1 1 1 1 a b i
      (insert k (A.term i) 1 c (insert k (A.term i) 0 d x)) =
      exteriorSign k (r+s) • cupOutCast31 k C r s 1 1 1 1 i
        (insert k (C.term (idx s 1 1 (idx r 1 1 i))) 1 c
          (b 1 (idx r 1 1 i) (a 1 i (insert k (A.term i) 0 d x)))) := by
  change (cupOutCast31 k C r s 1 1 1 1 i)
    (cupRow31 k r s (a 1 i) (b 1 (idx r 1 1 i))
      (insert k (A.term i) 1 c (insert k (A.term i) 0 d x))) = _
  rw [cupRow_both_positive_one31, map_smul]

#print axioms cupIdx31
#print axioms boundedCupCut31
#print axioms boundedCupCut_both_positive_one31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
