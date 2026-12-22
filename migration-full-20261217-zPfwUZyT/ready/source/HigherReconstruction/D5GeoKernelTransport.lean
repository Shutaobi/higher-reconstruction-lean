import HigherReconstruction.D5GeoKernelRaised
import HigherReconstruction.D5GeoGradedPair

/-! A graded comparison really does identify the two coefficient
bimodules, with the indicated H⁰ marking. Both actions are carried
through the actual signed representatives of the kernel, without using
the first Postnikov class. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace BarRead
open HHPrimitive HHPrimitive.COS HHBarMap HHBarMap.DGSide Periodic PeriodFold
open PeifferBar PeifferBar.Adjoined PeifferLinear PeifferBridge TwoTerm
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 125000
set_option maxRecDepth 7600


variable {Γ A : Type u} [Ring Γ] [Algebra k Γ] [Ring A] [Algebra k A]
    (Z : HAdjoin.Data k Γ) [Nontrivial Z.words.fragment.H0]
    (g : Graded (full W) (full Z))
    (α : W.words.fragment.H0 ≃ₐ[k] A)
    (δ : Z.words.fragment.H0 ≃ₐ[k] A)
    (mark : ∀ v, δ (fullH0 Z (g.g 0 v)) = α (fullH0 W v))

def moveOdd : LinearMap.ker (balanced W).bd ≃ₗ[k] LinearMap.ker (balanced Z).bd :=
  ((negative W).trans (g.g (-1))).trans (negative Z).symm

theorem read_move (x : LinearMap.ker (balanced W).bd) :
    negative Z (moveOdd W Z g x) = g.g (-1) (negative W x) :=
  (negative Z).apply_symm_apply _

include mark in
omit [Nontrivial W.words.fragment.H0] [Nontrivial Z.words.fragment.H0] in
theorem move_even (a : W.words.fragment.H0) :
    g.g 0 ((fullH0 W).symm a) = (fullH0 Z).symm ((α.trans δ.symm) a) := by
  apply (fullH0 Z).injective
  apply δ.injective
  rw [mark,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact (δ.apply_symm_apply _).symm

variable (s : (balanced W).Choice) (r : (balanced Z).Choice)

include mark in
theorem move_left (a : W.words.fragment.H0) (x : LinearMap.ker (balanced W).bd) :
    moveOdd W Z g ((Kernel.actions s).left a x) =
      (Kernel.actions r).left ((α.trans δ.symm) a) (moveOdd W Z g x) := by
  apply (negative Z).injective
  rw [read_move,left,left,read_move,g.mul,move_even W Z g α δ mark]

include mark in
theorem move_right (x : LinearMap.ker (balanced W).bd) (a : W.words.fragment.H0) :
    moveOdd W Z g ((Kernel.actions s).right x a) =
      (Kernel.actions r).right (moveOdd W Z g x) ((α.trans δ.symm) a) := by
  apply (negative Z).injective
  rw [read_move,right,right,read_move,g.mul,move_even W Z g α δ mark]

attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
variable {L L' : AlgebraDG k} {R S : Type u} [Ring R] [Algebra k R] [Ring S] [Algebra k S]
    {b : Booth (full W) L} {b' : Booth (full Z) L'}
    {p : Period L} {q : Period L'} {m : Mark L R} {n : Mark L' S}
    {φ : R ≃ₐ[k] S} (f : PeriodFold.Pair b b' p q m n φ)

theorem move_raised (x : LinearMap.ker (balanced W).bd) :
    f.whole.g 1 (raised W b p m x) = raised Z b' q n (moveOdd W Z f.base x) := by
  rw [raised_apply,raised_apply,f.whole.mul,f.period,read_move,f.square (-1) (by decide)]

theorem move_folded (γ : p.Target ≃ₐ[k] q.Target)
    (square : ∀ i : ℤ, ∀ v, q.π i (f.whole.g i v) = γ (p.π i v))
    (x : LinearMap.ker (balanced W).bd) :
    γ (folded W b p m x).val = (folded Z b' q n (moveOdd W Z f.base x)).val := by
  change γ (p.π (-1) (b.xi.onH (-1) (negative W x))) =
    q.π (-1) (b'.xi.onH (-1) (negative Z (moveOdd W Z f.base x)))
  rw [←square,read_move,f.square (-1) (by decide)]

end BarRead
end HigherReconstruction.D5Contact.Formal.Geometry
