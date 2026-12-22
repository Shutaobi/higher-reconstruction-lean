import HigherReconstruction.HHPrimitiveFullExt
import HigherReconstruction.HHBlockLift

/-!
# §4: finite Postnikov determination, conditions (i) and (ii)

Work after the manuscript's change of coefficients along H⁰(f). Thus
both H⁰ projections have target R, and the lower arrows agree with the
fixed H⁰ identification. One central ring for R suffices; neither dg
algebra carries any chosen action of this ring. Degree q is suspended:
d = −q and the given level q+1 is P_{d−2}, not P_{d−1}.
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
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}


open Cut
variable {Q Q' J J' : Type u} [Ring Q] [Algebra k Q] [Ring Q'] [Algebra k Q']
  {U : Model k J R} {U' : Model k J' R}
  {P : DGSide U Q} {P' : DGSide U' Q'} (L : Resolutions P) (L' : Resolutions P')
  (t : Transition M U) (t' : Transition N U')
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U t.amap)))
  (qi' : Function.Bijective (Unary.onH (N.d₁_unary U' t'.amap)))
variable (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0) (deep : q ≤ -2)
variable (coords : Function.Bijective M.zeroCoordinates)
  (coords' : Function.Bijective N.zeroCoordinates)
  (fg : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P t (minUnary m) qi coords).Graded i))
  (fg' : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P' t' (minUnary n) qi' coords').Graded i))


variable (bound : ∀ i j, -q < j → Subsingleton (pairExt L i j))
  (bound' : ∀ i j, -q < j → Subsingleton (pairExt L' i j))

variable (roots : Block.RootCondition k)
variable {Z : Type u} [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] (I : Ideal Z)
  [IsAdicComplete I Z] (hI : I ≤ Ideal.jacobson ⊥)
  (residue : Function.Surjective (algebraMap k (Z ⧸ I)))

set_option maxHeartbeats 1200000 in
include qi qi' m n deep coords coords' fg fg' roots bound bound' hI residue in
theorem lifting_rule
  (matrix : ∀ i, Module.finrank k (pairLinear L' i (-q)) =
    Module.finrank k (pairLinear L i (-q))) :
    HasLifts M N q deep := by
  intro r hr x _
  exact Cut.lift_from_dg L L' t t' qi qi' x.f x.g m n (by omega) x.e x.e' x.inv x.inv'
    coords coords' fg fg' (-q) (by omega) bound bound' matrix roots I hI residue

set_option maxHeartbeats 1200000 in
include qi qi' m n deep coords coords' fg fg' roots bound bound' hI residue in
theorem extends_iff_matrix (x : Frame M N q) :
    ExtendsPair x ↔
    ∀ i, Module.finrank k (pairLinear L' i (-q)) = Module.finrank k (pairLinear L i (-q)) := by
  refine ⟨matrix_of_extension L L' t t' qi qi' m n x,fun eq => ?_⟩
  exact extend m n deep (lifting_rule L L' t t' qi qi' m n deep coords coords' fg fg'
    bound bound' roots I hI residue eq) x

#print axioms lifting_rule
#print axioms extends_iff_matrix
end HigherReconstruction.HHPrimitive

