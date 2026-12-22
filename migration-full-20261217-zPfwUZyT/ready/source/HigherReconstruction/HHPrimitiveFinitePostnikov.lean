import HigherReconstruction.HHPrimitivePostnikov
import HigherReconstruction.HHPrimitiveFixedStage

/-!
# §4: a single prescribed P_{d−2} map and the three-dimensional corollary

The argument takes a strict Taylor map on the genuine retained alphabets
with invertible unary coefficient. No inverse Taylor array nor padded
lower arrow is an additional parameter. In the conclusion the restriction
is equality of the square involving both actual cut projections.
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
variable (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0) (d : ℤ) (hd : 2 ≤ d)
variable (coords : Function.Bijective M.zeroCoordinates)
  (coords' : Function.Bijective N.zeroCoordinates)
  (fg : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P t (minUnary m) qi coords).Graded i))
  (fg' : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P' t' (minUnary n) qi' coords').Graded i))


variable (bound : ∀ i j, d < j → Subsingleton (pairExt L i j))
  (bound' : ∀ i j, d < j → Subsingleton (pairExt L' i j))

variable (roots : Block.RootCondition k)
variable {Z : Type u} [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] (I : Ideal Z)
  [IsAdicComplete I Z] (hI : I ≤ Ideal.jacobson ⊥)
  (residue : Function.Surjective (algebraMap k (Z ⧸ I)))


set_option maxHeartbeats 1300000 in
include qi qi' m n d hd coords coords' fg fg' roots bound bound' hI residue in
theorem determination
    (f : Transition (model M m (show 1-d ≤ -1 by omega))
      (model N n (show 1-d ≤ -1 by omega)))
    (z : f.f [] = 0) (iso : Function.Bijective (unary f.f)) :
    let hP := HHSemi.presents_minimal P t (minUnary m) qi coords
    let hP' := HHSemi.presents_minimal P' t' (minUnary n) qi' coords'
    let h : 1-d ≤ -1 := by omega
    (Extends m n h f ↔ SameMatrix L L' d) ∧
    (SameMatrix L L' d ↔ SameHead hP hP' (1-d)) ∧
    (SameHead hP hP' (1-d) ↔ Extends m n h f) ∧
    (SameLayer hP hP' (1-d) ↔ Extends m n h f) := by
  intro hP hP' h
  obtain ⟨g,_,inv,inv'⟩ := Coal.inverse_transition f z iso
  have flip : -(1-d-1) = d := by omega
  have T := finite_postnikov L L' t t' qi qi' m n (q:=1-d-1) (by omega)
    coords coords' fg fg' (by rw [flip]; exact bound) (by rw [flip]; exact bound')
    roots I hI residue (Frame.fromStage m n h f g inv inv')
  dsimp only at T
  rw [flip,sub_add_cancel,← extends_iff m n h f g inv inv'] at T
  exact T

def kronecker (i : Pair k R) : ℕ := by
  classical
  exact if Nonempty (i.1.carrier ≃ₗ[Rᵐᵒᵖ] i.2.carrier) then 1 else 0

set_option maxHeartbeats 1100000 in
include qi qi' m n coords coords' fg fg' roots hI residue in
theorem three
    (above : ∀ i j, 3 < j → Subsingleton (pairExt L i j))
    (above' : ∀ i j, 3 < j → Subsingleton (pairExt L' i j))
    (delta : ∀ i, Module.finrank k (pairLinear L i 3) = kronecker i)
    (delta' : ∀ i, Module.finrank k (pairLinear L' i 3) = kronecker i)
    (f : Transition (model M m (show -2 ≤ (-1:ℤ) by decide))
      (model N n (show -2 ≤ (-1:ℤ) by decide)))
    (z : f.f [] = 0) (iso : Function.Bijective (unary f.f)) :
    Extends m n (show -2 ≤ (-1:ℤ) by decide) f :=
  (determination L L' t t' qi qi' m n 3 (by decide) coords coords' fg fg' above above'
    roots I hI residue f z iso).1.mpr (fun i => (delta' i).trans (delta i).symm)

#print axioms determination
#print axioms three
end Cut
end HigherReconstruction.HHPrimitive

