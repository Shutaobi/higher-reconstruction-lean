import HigherReconstruction.HHPrimitiveAllExt

/-!
# §4: the criterion with no choice of resolutions and no bundled simples

Explicit nonpositive dg models, their minimal comparisons and the fixed
lower Taylor array are the geometric/algebraic inputs. The field condition
is literally existence of a root for every nonconstant polynomial. The
central ring on the already identified H⁰ is complete local with residue
k, as in the manuscript. There is no central action on Q in the statement.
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


namespace Intrinsic
open Cut

variable {Q Q' J J' : Type u} [Ring Q] [Algebra k Q] [Ring Q'] [Algebra k Q']
  {U : Model k J R} {U' : Model k J' R}
  {P : DGSide U Q} {P' : DGSide U' Q'}
  (t : Transition M U) (t' : Transition N U')
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U t.amap)))
  (qi' : Function.Bijective (Unary.onH (N.d₁_unary U' t'.amap)))
variable (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0) (d : ℤ) (hd : 2 ≤ d)
variable (coords : Function.Bijective M.zeroCoordinates)
  (coords' : Function.Bijective N.zeroCoordinates)
  (fg : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P t (minUnary m) qi coords).Graded i))
  (fg' : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P' t' (minUnary n) qi' coords').Graded i))




variable (above : Above P d) (above' : Above P' d)
  (roots : Block.RootCondition k)
  (Z : Type u) [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] [IsLocalRing Z]
  [IsAdicComplete (IsLocalRing.maximalIdeal Z) Z]
  (residue : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))

set_option maxHeartbeats 1400000 in
include qi qi' m n d hd coords coords' fg fg' roots above above' residue in
theorem postnikov
    (f : Transition (model M m (show 1-d ≤ -1 by omega))
      (model N n (show 1-d ≤ -1 by omega)))
    (z : f.f [] = 0) (iso : Function.Bijective (unary f.f)) :
    let hP := HHSemi.presents_minimal P t (minUnary m) qi coords
    let hP' := HHSemi.presents_minimal P' t' (minUnary n) qi' coords'
    let h : 1-d ≤ -1 := by omega
    (Extends m n h f ↔ Matrix P P' d) ∧
    (Matrix P P' d ↔ SameHead hP hP' (1-d)) ∧
    (SameHead hP hP' (1-d) ↔ Extends m n h f) ∧
    (SameLayer hP hP' (1-d) ↔ Extends m n h f) := by
  intro hP hP' h
  let L := canonical P
  let L' := canonical P'
  let I := IsLocalRing.maximalIdeal Z
  have hI : I ≤ Ideal.jacobson ⊥ := IsLocalRing.maximalIdeal_le_jacobson ⊥
  have cmp := matrix_iff L L' I hI residue (d := d)
  have T := determination L L' t t' qi qi' m n d hd coords coords' fg fg'
    (to_bound L above) (to_bound L' above') roots I hI residue f z iso
  exact ⟨T.1.trans cmp.symm,cmp.trans T.2.1,T.2.2⟩

#print axioms postnikov
end Intrinsic
end HigherReconstruction.HHPrimitive

