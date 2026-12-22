import HigherReconstruction.PeifferCYDelta
import HigherReconstruction.PeifferPeriodicFinite
import HigherReconstruction.HHCOSWindowThree

/-! # From the input comparison theorems to the dimension-three lifting criterion

Only the strictly unital minimal transfer is requested here, not any
estimates, degreewise rank comparison or data about a second object.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR
open HHPrimitive COS HHBarMap
universe u

open HHArityCone Periodic
variable {k Λ A I Q : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Nontrivial Λ]
  [Ring A] [Algebra k A] [Ring Q] [Algebra k Q]
  {U : Model k I A} {P : DGSide U Q} {L : AlgebraDG k}

structure Transfer (P : DGSide U Q) where
  J : Type u
  M : Model k J A
  t : Transition M U
  qi : Function.Bijective (Unary.onH (M.d₁_unary U t.amap))
  m : ∀ a, M.m [a] = 0
  coords : Function.Bijective M.zeroCoordinates

namespace Transfer
variable (s : Transfer P)

def pres : HHSemi.Presents P :=
  HHSemi.presents_minimal P s.t (Cut.minUnary s.m) s.qi s.coords

def build (Z : Type u) [CommRing Z] [IsLocalRing Z] [Algebra k Z] [Algebra Z A]
    [IsScalarTower k Z A] [Module.Finite Z A]
    (residue : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))
    (q : Λ →ₐ[k] A) (surj : Function.Surjective q) (roots : Block.RootCondition k)
    (bcl : Restriction P q) (gd : GlobalBound k Λ) (cy : RightCY k Λ)
    (b : Booth (COS.side P) L) (u : PeriodUnit L (-2))
    (minus : Module.Finite A (s.pres.Graded (-1))) : ThreeData P where
  A := s.J
  M := s.M
  t := s.t
  qi := s.qi
  m := s.m
  coords := s.coords
  fg := fun i hi => finite s.pres b u minus i hi.le
  above := above P q Z residue bcl gd
  delta := delta P q Z residue bcl surj roots cy

#print axioms build
end Transfer
end HigherReconstruction.PeifferBar.NCCR

