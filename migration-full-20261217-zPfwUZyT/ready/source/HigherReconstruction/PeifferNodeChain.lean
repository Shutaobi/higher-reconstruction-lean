import HigherReconstruction.PeifferNodeLocalBase
import HigherReconstruction.PeifferNodeParameters
import HigherReconstruction.PeifferPrimeCube

/-! # A chain definition of Krull dimension three and an explicit
lower-bound flag at the node: 0 < (u,w) < (u,v,w) < (s,u,v,w). -/
noncomputable section
namespace HigherReconstruction.PrimeGrowth
open IsLocalRing
universe u
variable {R : Type u} [CommRing R]

def ThreeBelow (R : Type u) [CommRing R] : Prop :=
  ∃ A B C D : Ideal R, A.IsPrime ∧ B.IsPrime ∧ C.IsPrime ∧ D.IsPrime ∧
    A<B ∧ B<C ∧ C<D

def ThreeAbove (R : Type u) [CommRing R] : Prop :=
  ∀ A B C D E : Ideal R, A.IsPrime → B.IsPrime → C.IsPrime → D.IsPrime → E.IsPrime →
    A<B → B<C → C<D → D<E → False

def Three (R : Type u) [CommRing R] : Prop := ThreeBelow R ∧ ThreeAbove R

theorem exact_three {k : Type u} [Field k] [Algebra k R] [IsNoetherianRing R] [IsLocalRing R]
    (jets : Cubic k (maximalIdeal R)) (lower : ThreeBelow R) : Three R := by
  refine ⟨lower,?_⟩
  intro _ _ _ _ _ p q t u v a b c d
  exact upper k _ (maximalIdeal.isMaximal R).ne_top jets p q t u a b c
    (d.trans_le (le_maximalIdeal v.ne_top))

end HigherReconstruction.PrimeGrowth

namespace HigherReconstruction.ResidueDual.Node
open PowerSeries IsLocalRing PrimeGrowth
universe u
variable (k : Type u) [Field k]
attribute [local instance] fixed_local

def plane : Fixed k →+* PowerSeries (O k) :=
  constantCoeff.comp (algebraMap (Fixed k) (Triple k))

theorem strict_plane : (⊥ : Ideal (Fixed k)) < RingHom.ker (plane k) := by
  apply lt_of_le_not_ge bot_le
  intro h
  have a : (reflection k).squareA ∈ RingHom.ker (plane k) := by
    change constantCoeff (X ^ 2 : Triple k) = 0
    rw [map_pow,constantCoeff_X,zero_pow (by decide : 2 ≠ 0)]
  have z := congrArg Subtype.val (Ideal.mem_bot.mp (h a))
  exact (pow_ne_zero 2 X_ne_zero) (show (X : Triple k)^2=0 from z)

theorem strict_line : RingHom.ker (plane k) < RingHom.ker (reflection k).axis := by
  apply lt_of_le_not_ge
  · intro x h
    change constantCoeff (constantCoeff x.val) = 0
    change constantCoeff x.val = 0 at h
    rw [h,map_zero]
  · intro h
    have a : (reflection k).squareB ∈ RingHom.ker (reflection k).axis := by
      change constantCoeff (constantCoeff (C X ^ 2 : Triple k)) = 0
      rw [map_pow,constantCoeff_C,map_pow,constantCoeff_X,zero_pow (by decide : 2 ≠ 0)]
    have z := h a
    change constantCoeff (C X ^ 2 : Triple k) = 0 at z
    rw [map_pow,constantCoeff_C] at z
    exact pow_ne_zero 2 X_ne_zero z

variable [NeZero (2:k)]
theorem strict_point : RingHom.ker (reflection k).axis < maximalIdeal (Fixed k) := by
  apply lt_of_le_not_ge (le_maximalIdeal (RingHom.ker_isPrime _).ne_top)
  intro h
  obtain ⟨y,hy⟩ := (reflection k).axis_onto X
  have g : y ∈ maximalIdeal (Fixed k) := (maximal y).mpr (by
    change constantCoeff ((reflection k).axis y)=0
    rw [hy,constantCoeff_X])
  exact X_ne_zero (hy.symm.trans (h g))

theorem lower : ThreeBelow (Fixed k) := by
  exact ⟨⊥,_,_,_,Ideal.bot_prime, RingHom.ker_isPrime (plane k),
    RingHom.ker_isPrime (reflection k).axis, inferInstance,
    strict_plane k, strict_line k, strict_point k⟩

#print axioms lower
end HigherReconstruction.ResidueDual.Node
