import HigherReconstruction.HHCellCanonical
import HigherReconstruction.HHBlockFamily

/-!
# The critical lift without any supplied list of simple bimodules

The input Ext matrix still runs over the original simple *right*
modules.  The derived family of simple *bimodules* is needed only
inside the proof, to align the two corrected blocks.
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

namespace Cut

variable {Q Q' J J' : Type u} [Ring Q] [Algebra k Q] [Ring Q'] [Algebra k Q']
  {U : Model k J R} {U' : Model k J' R}
  {P : DGSide U Q} {P' : DGSide U' Q'} (L : Resolutions P) (L' : Resolutions P')
  (t : Transition M U) (t' : Transition N U')
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U t.amap)))
  (qi' : Function.Bijective (Unary.onH (N.d₁_unary U' t'.amap)))
variable (l : LowerArrow M N q) (g : LowerArrow N M q)
  (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)
  (deep : q ≤ -2) (e : l.f [] = 0) (e' : g.f [] = 0)
  (inv : l.Retracts g) (inv' : g.Retracts l)
variable (coords : Function.Bijective M.zeroCoordinates)
  (coords' : Function.Bijective N.zeroCoordinates)
  (fg : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P t (minUnary m) qi coords).Graded i))
  (fg' : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P' t' (minUnary n) qi' coords').Graded i))

section Critical
variable (bound : ∀ i j, -q < j → Subsingleton (pairExt L i j))
  (bound' : ∀ i j, -q < j → Subsingleton (pairExt L' i j))
  (matrix : ∀ i, Module.finrank k (pairLinear L' i (-q)) =
    Module.finrank k (pairLinear L i (-q)))
  (eig : EigenInput k)
variable {Z : Type u} [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] (I : Ideal Z)
  [IsAdicComplete I Z] (hI : I ≤ Ideal.jacobson ⊥)
  (residue : Function.Surjective (algebraMap k (Z ⧸ I)))

set_option maxHeartbeats 1400000 in
include qi qi' m n deep e e' inv inv' coords coords' fg fg' matrix eig bound bound'
  hI residue in
theorem critical_dg :
    ∃ (F : Lift l (by omega)) (G : Lift g (by omega)),
      Function.Bijective (topUnary q F.property.grade) ∧
      Function.Bijective (topUnary q G.property.grade) := by
  letI := finite_residue k Z I residue
  obtain ⟨J,f,G,hd,hg⟩ := Block.exists_family (R:=R) I hI eig
  letI := f
  refine critical_from_dg L L' t t' qi qi' l g m n deep e e' inv inv' coords coords' fg fg'
    bound bound' matrix eig (fun i => (G i).carrier) I hI residue hd ?_
  intro Y _ _ _ _ _ _
  exact hg {carrier := Y}

end Critical
end Cut
end HigherReconstruction.HHPrimitive
