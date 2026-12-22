import HigherReconstruction.HHBlockCritical
import HigherReconstruction.HHBlockField

/-!
# One lifting operation for every step of the reconstruction tower

All target labels are retained-letter coordinates. At the critical
degree use the rank comparison exactly once. Each subsequent step
uses only the same upper bounds, never a new rank comparison.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {r p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}

namespace Cut

variable {Q Q' J J' : Type u} [Ring Q] [Algebra k Q] [Ring Q'] [Algebra k Q']
  {U : Model k J R} {U' : Model k J' R}
  {P : DGSide U Q} {P' : DGSide U' Q'} (L : Resolutions P) (L' : Resolutions P')
  (t : Transition M U) (t' : Transition N U')
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U t.amap)))
  (qi' : Function.Bijective (Unary.onH (N.d₁_unary U' t'.amap)))
variable (l : LowerArrow M N r) (g : LowerArrow N M r)
  (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)
  (deep : r ≤ -2) (e : l.f [] = 0) (e' : g.f [] = 0)
  (inv : l.Retracts g) (inv' : g.Retracts l)
variable (coords : Function.Bijective M.zeroCoordinates)
  (coords' : Function.Bijective N.zeroCoordinates)
  (fg : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P t (minUnary m) qi coords).Graded i))
  (fg' : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P' t' (minUnary n) qi' coords').Graded i))

variable (cutoff : ℤ) (high : cutoff ≤ -r)
  (bound : ∀ i j, cutoff < j → Subsingleton (pairExt L i j))
  (bound' : ∀ i j, cutoff < j → Subsingleton (pairExt L' i j))
  (matrix : ∀ i, Module.finrank k (pairLinear L' i cutoff) =
    Module.finrank k (pairLinear L i cutoff))
  (roots : Block.RootCondition k)
variable {Z : Type u} [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] (I : Ideal Z)
  [IsAdicComplete I Z] (hI : I ≤ Ideal.jacobson ⊥)
  (residue : Function.Surjective (algebraMap k (Z ⧸ I)))

set_option maxHeartbeats 1400000 in
include qi qi' m n deep e e' inv inv' coords coords' fg fg' roots high matrix bound bound'
  hI residue in
theorem lift_from_dg :
    ∃ (F : Lift l (by omega)) (G : Lift g (by omega)),
      Function.Bijective (topUnary r F.property.grade) ∧
      Function.Bijective (topUnary r G.property.grade) := by
  rcases high.eq_or_lt with h|h
  · subst cutoff
    exact critical_dg L L' t t' qi qi' l g m n deep e e' inv inv' coords coords' fg fg'
      bound bound' matrix (Block.eigen roots) I hI residue
  · exact later_from_dg L L' t t' qi qi' l g m n deep e e' inv inv' coords coords' fg fg'
      I hI residue (Block.eigen roots) cutoff h bound bound'

end Cut
end HigherReconstruction.HHPrimitive
